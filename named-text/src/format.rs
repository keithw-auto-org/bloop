//! Lays out named text nicely: spacing, line breaks and parentheses. Names, comments and
//! their order stay as they are, and so do blank lines between commands, but only one in a
//! row.
//!
//! - A command is on one line if it fits. Otherwise, each of its terms is on its own line.
//! - A call that is on one line has parentheses. One that doesn't fit has none, and its
//!   arguments are below it.
//!
//! Nothing depends on this being right: `format` makes sure that the result is a text for
//! the same Bloop program.

use std::mem::take;

/// How long a line should be at most. A word that is longer can't be broken.
const WIDTH: usize = 80;
const INDENT: usize = 2;

/// A word of a text, with the comments around it.
#[derive(Default)]
struct Word<'a> {
    text: &'a str,
    /// Those on lines of their own before it, and if there's a blank line before each.
    before: Vec<Comment<'a>>,
    /// One that is after it on the same line.
    after: Option<&'a str>,
    /// Whether there's a blank line right before it.
    blank: bool,
}

struct Comment<'a> {
    text: &'a str,
    blank: bool,
}

/// The words of a valid text. The last one is empty, and has the comments at the end.
fn words(text: &str) -> Vec<Word<'_>> {
    let mut words: Vec<Word> = Vec::new();
    let mut next = Word::default();
    let mut blank = false;
    for line in text.split('\n') {
        let end = line.find('#').unwrap_or(line.len());
        let (code, comment) = line.split_at(end);
        let mut has_words = false;
        let mut rest = code;
        while let Some(start) = rest.find(|c| !matches!(c, ' ' | '\t')) {
            rest = &rest[start..];
            let length = match rest.find([' ', '\t', '(', ')']) {
                Some(0) => 1,
                Some(length) => length,
                None => rest.len(),
            };
            next.text = &rest[..length];
            next.blank = take(&mut blank);
            words.push(take(&mut next));
            has_words = true;
            rest = &rest[length..];
        }
        let comment = comment.trim_end();
        match words.last_mut() {
            Some(word) if has_words && !comment.is_empty() => word.after = Some(comment),
            _ if !comment.is_empty() => {
                next.before.push(Comment { text: comment, blank: take(&mut blank) });
            }
            _ => blank |= !has_words,
        }
    }
    words.push(next);
    words
}

/// A part of a command: some word, or a term. The arguments of a call follow it in the list
/// of all parts.
struct Part<'a> {
    /// With its leading bits, and without parentheses.
    text: String,
    before: Vec<Comment<'a>>,
    after: Vec<&'a str>,
    /// Comments after its last argument.
    at_end: Vec<&'a str>,
    is_term: bool,
    /// Where its arguments are.
    arguments: Vec<usize>,
    /// How long it is on one line, if it can be. It can't if there's a comment inside.
    width: Option<usize>,
}

/// Reads the words of a valid text.
struct Reader<'a> {
    words: std::vec::IntoIter<Word<'a>>,
    parts: Vec<Part<'a>>,
}

struct Command<'a> {
    before: Vec<Comment<'a>>,
    /// Whether there's a blank line after those, or before the command if there are none.
    blank: bool,
    /// The keyword, and what comes before the first term, as long as it's just words.
    parts: Vec<usize>,
}

fn is_command(word: &str) -> bool {
    ["define", "rewrite", "induct", "qed"].contains(&word)
}

impl<'a> Reader<'a> {
    fn peek(&self) -> &str {
        self.words.as_slice()[0].text
    }

    fn next(&mut self) -> Word<'a> {
        self.words.next().expect("a valid text has this word")
    }

    /// Some word that isn't a term.
    fn word(&mut self) -> usize {
        let word = self.next();
        self.parts.push(Part {
            text: word.text.into(),
            before: word.before,
            after: word.after.into_iter().collect(),
            at_end: Vec::new(),
            is_term: false,
            arguments: Vec::new(),
            width: None,
        });
        self.parts.len() - 1
    }

    /// The start of a term, up to its first argument, and how many `(` it has. The bits before
    /// and in parentheses go together.
    fn head(&mut self) -> (usize, usize) {
        let (mut bits, mut open) = (String::new(), 0);
        let mut before = Vec::new();
        loop {
            let word = self.next();
            before.extend(word.before);
            // Comments between bits and parentheses go before all of it.
            let count = word.text.bytes().take_while(|c| b"01".contains(c)).count();
            let (more, rest) = word.text.split_at(count);
            bits += more;
            let rest = if count > 0 { rest.strip_prefix('.').unwrap_or(rest) } else { rest };
            let is_whole = rest != "(" && !(rest.is_empty() && word.text.ends_with('.'));
            if is_whole {
                let text = match (bits.is_empty(), rest) {
                    (true, rest) => rest.into(),
                    // `01` and `0.(1)` and `01.(e)` are all the same.
                    (false, "" | "e") => bits,
                    (false, rest) => format!("{bits}.{rest}"),
                };
                self.parts.push(Part {
                    text,
                    before,
                    after: word.after.into_iter().collect(),
                    at_end: Vec::new(),
                    is_term: true,
                    arguments: Vec::new(),
                    width: None,
                });
                return (self.parts.len() - 1, open);
            }
            open += usize::from(rest == "(");
            before.extend(word.after.map(|text| Comment { text, blank: false }));
        }
    }

    /// A term. Those can be very deep, so this has its own stack.
    fn term(&mut self) -> usize {
        // The calls around, how many `(` each has, and how many arguments still come.
        let mut around: Vec<(usize, usize, usize)> = Vec::new();
        loop {
            let (mut part, open) = self.head();
            if self.parts[part].text.contains("f.") {
                around.push((part, open, 2));
                continue;
            }
            self.close(part, open);
            // It may be the last argument of some calls around it.
            loop {
                let Some((call, open, left)) = around.last_mut() else { return part };
                self.parts[*call].arguments.push(part);
                *left -= 1;
                if *left > 0 {
                    break;
                }
                let (call, open) = (*call, *open);
                around.pop();
                // What is after its last argument is after all of it.
                let last = &mut self.parts[part];
                let mut comments = if last.arguments.is_empty() { take(&mut last.after) } else { Vec::new() };
                comments.append(&mut last.at_end);
                self.parts[call].at_end = comments;
                self.close(call, open);
                part = call;
            }
        }
    }

    /// Reads the `)` of a part.
    fn close(&mut self, part: usize, open: usize) {
        for _ in 0..open {
            let word = self.next();
            let comments = word.before.into_iter().map(|c| c.text).chain(word.after);
            self.parts[part].at_end.extend(comments);
        }
    }

    fn command(&mut self) -> Command<'a> {
        let blank = self.words.as_slice()[0].blank;
        let keyword = self.word();
        let before = take(&mut self.parts[keyword].before);
        let mut parts = vec![keyword];
        while !self.peek().is_empty() && !is_command(self.peek()) {
            let word = self.peek();
            let is_name = parts.len() == 1 && self.parts[keyword].text != "qed";
            let is_function = parts.len() == 2 && self.parts[keyword].text == "induct";
            let is_path = word.bytes().all(|c| b"SAB".contains(&c));
            let is_equation = word.starts_with("t.") || word.starts_with("f.") && word.contains('@');
            let is_word = is_name || is_function || is_path || is_equation;
            parts.push(if is_word { self.word() } else { self.term() });
        }
        Command { before, blank, parts }
    }
}

/// The text so far. It knows where the current line starts, and if it has a comment.
#[derive(Default)]
struct Output {
    text: String,
    has_comment: bool,
}

impl Output {
    fn line(&mut self, indent: usize) {
        if !self.text.is_empty() && !self.text.ends_with('\n') {
            self.text.push('\n');
        }
        self.text.extend(std::iter::repeat_n(' ', indent));
        self.has_comment = false;
    }

    /// A new line that isn't indented, maybe after a blank one, but not at the very start.
    fn start_line(&mut self, blank: bool) {
        self.line(0);
        if blank && !self.text.is_empty() {
            self.text.push('\n');
        }
    }

    fn is_at_start(&self) -> bool {
        self.text.ends_with([' ', '\n']) || self.text.is_empty()
    }

    /// A word, or some that stay together.
    fn word(&mut self, text: &str, indent: usize) {
        if self.has_comment {
            self.line(indent);
        }
        if !self.is_at_start() {
            self.text.push(' ');
        }
        self.text += text;
    }

    fn own_line(&mut self, comment: &str, indent: usize) {
        if !self.is_at_start() || self.has_comment {
            self.line(indent);
        }
        self.text += comment;
        self.has_comment = true;
    }

    /// A comment after what is on this line. A second one goes on a line of its own.
    fn after(&mut self, comment: &str, indent: usize) {
        if self.has_comment {
            self.line(indent);
        } else {
            self.text += "  ";
        }
        self.text += comment;
        self.has_comment = true;
    }
}

/// Finds out how long each part is on one line.
fn measure(parts: &mut [Part]) {
    // The arguments of a call come after it.
    for i in (0..parts.len()).rev() {
        let part = &parts[i];
        let mut width = Some(part.text.len());
        if !part.arguments.is_empty() {
            // Its own comments would be inside, and those of its arguments but the last one.
            // To keep it simple, none can have any.
            let is_plain = |p: &Part| p.before.is_empty() && p.after.is_empty() && p.at_end.is_empty();
            let arguments = || part.arguments.iter().map(|&a| &parts[a]);
            let all: Option<usize> = arguments().map(|a| a.width.map(|w| w + 1)).sum();
            let can = part.after.is_empty() && arguments().all(is_plain);
            width = all.filter(|_| can).map(|all| part.text.len() + 2 + all);
        }
        parts[i].width = width;
    }
}

/// A part on one line.
fn on_one_line(parts: &[Part], part: usize) -> String {
    let mut text = String::new();
    // What is left to write: a part, or what comes after its arguments.
    let mut todo = vec![Some(part)];
    while let Some(next) = todo.pop() {
        let Some(part) = next else {
            text.push(')');
            continue;
        };
        if !text.is_empty() {
            text.push(' ');
        }
        let part = &parts[part];
        if part.arguments.is_empty() {
            text += &part.text;
            continue;
        }
        let name = part.text.find("f.").expect("it's a call");
        text += &part.text[..name];
        text.push('(');
        text += &part.text[name..];
        todo.push(None);
        todo.extend(part.arguments.iter().rev().map(|&a| Some(a)));
    }
    text
}

/// Writes a term from the start of a line.
fn write_term(out: &mut Output, parts: &[Part], part: usize, indent: usize) {
    enum Todo {
        Part(usize, usize),
        End(usize, usize),
    }
    let mut todo = vec![Todo::Part(part, indent)];
    while let Some(next) = todo.pop() {
        match next {
            Todo::Part(part, indent) => {
                let this = &parts[part];
                out.line(indent);
                for comment in &this.before {
                    out.own_line(comment.text, indent);
                }
                if this.width.is_some_and(|width| indent + width <= WIDTH) {
                    out.word(&on_one_line(parts, part), indent);
                } else {
                    out.word(&this.text, indent);
                    for &argument in this.arguments.iter().rev() {
                        // The end of this comes after all of its arguments.
                        if Some(&argument) == this.arguments.last() {
                            todo.push(Todo::End(part, indent));
                        }
                        todo.push(Todo::Part(argument, indent + INDENT));
                    }
                }
                this.after.iter().for_each(|comment| out.after(comment, indent));
                if this.arguments.is_empty() || this.width.is_some_and(|w| indent + w <= WIDTH) {
                    this.at_end.iter().for_each(|comment| out.after(comment, indent));
                }
            }
            Todo::End(part, indent) => {
                parts[part].at_end.iter().for_each(|comment| out.after(comment, indent));
            }
        }
    }
}

fn write_command(out: &mut Output, parts: &[Part], command: &Command) {
    for comment in &command.before {
        out.start_line(comment.blank);
        out.own_line(comment.text, 0);
    }
    out.start_line(command.blank);
    // On one line, only the last part can have a comment, after it.
    let last = command.parts.len() - 1;
    let fits = |(i, &part): (usize, &usize)| {
        let part = &parts[part];
        let is_plain = part.before.is_empty() && (i == last || part.after.is_empty() && part.at_end.is_empty());
        part.width.filter(|_| is_plain && (part.arguments.is_empty() || part.after.is_empty())).map(|w| w + 1)
    };
    let width: Option<usize> = command.parts.iter().enumerate().map(fits).sum();
    let is_short = width.is_some_and(|width| width - 1 <= WIDTH);
    for (i, &part) in command.parts.iter().enumerate() {
        let this = &parts[part];
        if is_short {
            out.word(&on_one_line(parts, part), 0);
            this.after.iter().chain(&this.at_end).for_each(|comment| out.after(comment, INDENT));
        } else if this.is_term {
            write_term(out, parts, part, INDENT);
        } else {
            // Words stay together, but not after a term.
            let follows_term = i > 0 && parts[command.parts[i - 1]].is_term;
            if follows_term || !this.before.is_empty() {
                out.line(INDENT);
            }
            this.before.iter().for_each(|comment| out.own_line(comment.text, INDENT));
            out.word(&this.text, INDENT);
            this.after.iter().for_each(|comment| out.after(comment, INDENT));
        }
    }
}

/// Lays out a valid text. Doing it again doesn't change anything more.
pub fn layout(text: &str) -> String {
    let mut text = once(text);
    // If a term has several comments inside, they can end up at another word. Then the next
    // time still moves them, but that comes to an end soon.
    for _ in 0..10 {
        let next = once(&text);
        if next == text {
            break;
        }
        text = next;
    }
    text
}

fn once(text: &str) -> String {
    let mut reader = Reader { words: words(text).into_iter(), parts: Vec::new() };
    let mut commands = Vec::new();
    while !reader.peek().is_empty() {
        commands.push(reader.command());
    }
    let end = reader.next();
    let mut parts = reader.parts;
    measure(&mut parts);
    let mut out = Output::default();
    commands.iter().for_each(|command| write_command(&mut out, &parts, command));
    for comment in &end.before {
        out.start_line(comment.blank);
        out.own_line(comment.text, 0);
    }
    if !out.text.is_empty() && !out.text.ends_with('\n') {
        out.text.push('\n');
    }
    out.text
}
