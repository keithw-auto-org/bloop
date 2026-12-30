//! Named text in plain Rust, written on its own, to compare the Bloop functions with.
#![allow(dead_code)]

use bloop::{Case, Command, Eqn, Fact, Step, Tail, Term};

/// A program with names and parentheses. For each call that has those, this has the number of
/// its term, counting all in the order in which they start.
#[derive(Clone, Debug, PartialEq)]
pub struct Named {
    pub program: Vec<Command>,
    pub functions: Vec<String>,
    pub theorems: Vec<String>,
    pub parentheses: Vec<usize>,
}

/// Writes a program as tokens and as bits, both at once.
struct Writer<'a> {
    named: &'a Named,
    tokens: String,
    names: Vec<bool>,
    bits: Vec<bool>,
    terms: usize,
    given: [usize; 2],
}

impl Named {
    /// The tokens for this, and its bits as a program of the layer.
    pub fn write(&self) -> (String, Vec<bool>) {
        let mut w = Writer {
            named: self, tokens: String::new(), names: Vec::new(), bits: Vec::new(), terms: 0, given: [0; 2],
        };
        self.program.iter().for_each(|command| w.command(command));
        // The names come first, and then what marks the end of them.
        let end = "01".chars().map(|b| b == '1');
        (w.tokens, w.names.into_iter().chain(end).chain(w.bits).collect())
    }

    pub fn canonical(&self) -> Named {
        let names = |kind: &[String]| (0..kind.len()).map(|n| n.to_string()).collect();
        Named {
            program: self.program.clone(),
            functions: names(&self.functions),
            theorems: names(&self.theorems),
            parentheses: Vec::new(),
        }
    }
}

impl Writer<'_> {
    fn bits(&mut self, bits: &str) {
        self.bits.extend(bits.chars().map(|b| b == '1'));
    }

    fn index(&mut self, mut n: u32) {
        while n > 0 {
            self.bits(if n & 1 == 1 { "11" } else { "10" });
            n >>= 1;
        }
        self.bits("0");
    }

    /// The name of a function or theorem that is used.
    fn used(&mut self, kind: usize, n: u32) {
        let name = &[&self.named.functions, &self.named.theorems][kind][n as usize];
        self.tokens += &format!("{}.{name}", ["f", "t"][kind]);
        self.index(n);
    }

    fn given(&mut self, kind: usize) {
        let name = &[&self.named.functions, &self.named.theorems][kind][self.given[kind]];
        self.given[kind] += 1;
        let kind = ["f", "t"][kind];
        self.tokens += &format!("{kind}.{name} ");
        // Each character has 7 bits, after a 1, and 8 zeros end a name.
        for c in kind.bytes().chain(name.bytes()) {
            self.names.push(true);
            self.names.extend((0..7).map(|i| c >> i & 1 == 1));
        }
        self.names.extend([false; 8]);
    }

    fn command(&mut self, command: &Command) {
        match command {
            Command::Define(bodies) => {
                self.bits("00");
                self.tokens += "define ";
                self.given(0);
                bodies.iter().for_each(|t| self.term(t));
            }
            Command::Rewrite(fact, path, how) => {
                self.bits("01");
                self.tokens += "rewrite ";
                self.given(1);
                self.fact(fact);
                for step in path {
                    let (letter, bits) = match step {
                        Step::S => ("S", "01"),
                        Step::A => ("A", "10"),
                        Step::B => ("B", "11"),
                    };
                    self.tokens += letter;
                    self.bits(bits);
                }
                self.tokens += " ";
                self.bits("00");
                match how {
                    Some(eqn) => {
                        self.bits("0");
                        self.equation(eqn);
                    }
                    None => self.bits("1"),
                }
            }
            Command::Induct(f, p, t, facts) => {
                self.bits("10");
                self.tokens += "induct ";
                self.given(1);
                self.used(0, *f);
                self.tokens += " ";
                self.term(p);
                self.term(t);
                facts.iter().for_each(|f| self.fact(f));
            }
            Command::Qed(eqn, l, r) => {
                self.bits("11");
                self.tokens += "qed ";
                self.equation(eqn);
                self.term(l);
                self.term(r);
            }
        }
    }

    fn fact(&mut self, fact: &Fact) {
        match fact {
            Fact::Term(t) => {
                self.bits("0");
                self.term(t);
            }
            Fact::Eqn(e) => {
                self.bits("1");
                self.equation(e);
            }
        }
    }

    fn equation(&mut self, eqn: &Eqn) {
        match eqn {
            Eqn::Fn(f, case) => {
                self.bits("0");
                self.used(0, *f);
                let (word, bits) = match case {
                    Case::E => ("e", "0"),
                    Case::Zero => ("0", "10"),
                    Case::One => ("1", "11"),
                };
                self.tokens += &format!("@{word} ");
                self.bits(bits);
            }
            Eqn::Thm(n) => {
                self.bits("1");
                self.used(1, *n);
                self.tokens += " ";
            }
        }
    }

    fn term(&mut self, term: &Term) {
        let number = self.terms;
        self.terms += 1;
        for &b in &term.bits {
            self.bits(if b { "011" } else { "010" });
            self.tokens += if b { "1" } else { "0" };
        }
        let dot = if term.bits.is_empty() { "" } else { "." };
        match &term.tail {
            Tail::E => {
                self.tokens += if term.bits.is_empty() { "e " } else { " " };
                self.bits("00");
            }
            Tail::Var(n) => {
                self.tokens += &format!("{dot}v{n} ");
                self.bits("10");
                self.index(*n);
            }
            Tail::Call(f, a, b) => {
                let around = self.named.parentheses.contains(&number);
                self.tokens += match (around, dot) {
                    (true, "") => "( ",
                    (true, _) => ". ( ",
                    (false, dot) => dot,
                };
                self.bits(if around { "111" } else { "110" });
                self.used(0, *f);
                self.tokens += " ";
                self.term(a);
                self.term(b);
                self.tokens += if around { ") " } else { "" };
            }
        }
    }
}

/// What `tokenize` should do.
pub fn tokenize(text: &[u8]) -> Vec<u8> {
    let mut tokens = Vec::new();
    let mut in_word = false;
    let mut in_comment = false;
    for &c in text {
        if in_comment && c != b'\n' && (c == b'\t' || (b' '..=b'~').contains(&c)) {
            continue;
        }
        let was_comment = std::mem::take(&mut in_comment);
        let ends = |tokens: &mut Vec<u8>, in_word: &mut bool| {
            if std::mem::take(in_word) {
                tokens.push(b' ');
            }
        };
        match c {
            _ if was_comment && c != b'\n' => {
                tokens.push(c);
                in_word = true;
            }
            b'#' => {
                ends(&mut tokens, &mut in_word);
                in_comment = true;
            }
            b' ' | b'\t' | b'\n' => ends(&mut tokens, &mut in_word),
            b'(' | b')' => {
                ends(&mut tokens, &mut in_word);
                tokens.extend([c, b' ']);
            }
            _ => {
                tokens.push(c);
                in_word = true;
            }
        }
    }
    if in_word {
        tokens.push(b' ');
    }
    tokens
}

/// Reads tokens, if they are for a program.
struct Reader<'a> {
    words: std::iter::Peekable<std::str::Split<'a, char>>,
    functions: Vec<&'a str>,
    theorems: Vec<&'a str>,
    parentheses: Vec<usize>,
    terms: usize,
}

pub fn parse(tokens: &str) -> Option<Named> {
    let words: Vec<&str> = tokens.strip_suffix(' ').map_or(Vec::new(), |t| t.split(' ').collect());
    if words.is_empty() && !tokens.is_empty() {
        return None;
    }
    // The names come first, since one can be used before it's given.
    let given = |keywords: &[&str], kind: &str| -> Option<Vec<&str>> {
        let after = |pair: &[&'_ str]| keywords.contains(&pair[0]);
        words.windows(2).filter(|pair| after(pair)).map(|pair| pair[1].strip_prefix(kind)).collect()
    };
    let functions = given(&["define"], "f.")?;
    let theorems = given(&["rewrite", "induct"], "t.")?;
    for names in [&functions, &theorems] {
        let good = |name: &str| {
            !name.is_empty() && name.bytes().all(|c| c.is_ascii_graphic() && !b"()#@".contains(&c))
        };
        let once = |(i, name): (usize, &&str)| !names[..i].contains(name);
        if !names.iter().all(|name| good(name)) || !names.iter().enumerate().all(once) {
            return None;
        }
    }
    let tokens = tokens.strip_suffix(' ').unwrap_or("");
    let mut r = Reader {
        words: tokens.split(' ').peekable(), functions, theorems, parentheses: Vec::new(), terms: 0,
    };
    let mut program = Vec::new();
    while !tokens.is_empty() && r.words.peek().is_some() {
        program.push(r.command()?);
    }
    let own = |names: Vec<&str>| names.into_iter().map(String::from).collect();
    Some(Named {
        program, functions: own(r.functions), theorems: own(r.theorems), parentheses: r.parentheses,
    })
}

impl Reader<'_> {
    fn number(names: &[&str], name: &str) -> Option<u32> {
        names.iter().position(|n| *n == name).map(|n| n as u32)
    }

    fn command(&mut self) -> Option<Command> {
        let keyword = self.words.next()?;
        if keyword != "qed" {
            self.words.next()?;
        }
        Some(match keyword {
            "define" => Command::Define([self.term()?, self.term()?, self.term()?]),
            "rewrite" => {
                let fact = self.fact()?;
                let path = self.words.next()?.chars().map(|c| match c {
                    'S' => Some(Step::S),
                    'A' => Some(Step::A),
                    'B' => Some(Step::B),
                    _ => None,
                });
                let path: Vec<Step> = path.collect::<Option<_>>()?;
                if path.is_empty() {
                    return None;
                }
                let more = self.words.peek().is_some_and(|w| w.starts_with(['f', 't']));
                Command::Rewrite(fact, path, if more { Some(self.equation()?) } else { None })
            }
            "induct" => {
                let f = Reader::number(&self.functions, self.words.next()?.strip_prefix("f.")?)?;
                let (p, t) = (self.term()?, self.term()?);
                Command::Induct(f, p, t, [self.fact()?, self.fact()?, self.fact()?])
            }
            "qed" => Command::Qed(self.equation()?, self.term()?, self.term()?),
            _ => return None,
        })
    }

    fn equation(&mut self) -> Option<Eqn> {
        let word = self.words.next()?;
        if let Some(name) = word.strip_prefix("t.") {
            return Some(Eqn::Thm(Reader::number(&self.theorems, name)?));
        }
        let (name, case) = word.strip_prefix("f.")?.split_once('@')?;
        let case = match case {
            "e" => Case::E,
            "0" => Case::Zero,
            "1" => Case::One,
            _ => return None,
        };
        Some(Eqn::Fn(Reader::number(&self.functions, name)?, case))
    }

    fn fact(&mut self) -> Option<Fact> {
        let word = self.words.peek()?;
        let is_equation = word.starts_with("t.") || word.starts_with("f.") && word.contains('@');
        Some(if is_equation { Fact::Eqn(self.equation()?) } else { Fact::Term(self.term()?) })
    }

    fn term(&mut self) -> Option<Term> {
        let number = self.terms;
        self.terms += 1;
        let mut word = self.words.next()?;
        let count = word.bytes().take_while(|c| b"01".contains(c)).count();
        let bits: Vec<bool> = word.bytes().take(count).map(|c| c == b'1').collect();
        if count > 0 {
            word = &word[count..];
            if word.is_empty() {
                return Some(Term { bits, tail: Tail::E });
            }
            word = word.strip_prefix('.')?;
            if word.is_empty() {
                word = self.words.next().filter(|word| *word == "(")?;
            } else if !word.starts_with(['v', 'f']) {
                return None;
            }
        }
        // Parentheses have to be around a call.
        let around = word == "(";
        if around {
            self.parentheses.push(number);
            word = self.words.next().filter(|word| word.starts_with("f."))?;
        }
        let tail = if word == "e" {
            Tail::E
        } else if let Some(digits) = word.strip_prefix('v') {
            let plain = digits == "0" || !digits.is_empty() && !digits.starts_with('0');
            if !plain || !digits.bytes().all(|c| c.is_ascii_digit()) {
                return None;
            }
            Tail::Var(digits.parse().ok()?)
        } else {
            let f = Reader::number(&self.functions, word.strip_prefix("f.")?)?;
            Tail::Call(f, Box::new(self.term()?), Box::new(self.term()?))
        };
        if around && self.words.next()? != ")" {
            return None;
        }
        Some(Term { bits, tail })
    }
}

/// A small random generator, always the same.
pub struct Rng(pub u64);

impl Rng {
    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % n
    }

    pub fn pick<T: Clone>(&mut self, of: &[T]) -> T {
        of[self.below(of.len())].clone()
    }

    fn term(&mut self, functions: usize, depth: usize) -> Term {
        let bits = (0..self.pick(&[0, 0, 1, 3])).map(|_| self.below(2) == 1).collect();
        let tail = match self.below(4) {
            0 => Tail::E,
            1 | 2 if functions > 0 && depth > 0 => {
                let f = self.below(functions) as u32;
                Tail::Call(f, Box::new(self.term(functions, depth - 1)), Box::new(self.term(functions, depth - 1)))
            }
            _ => Tail::Var(self.pick(&[0, 1, 2, 10, 99, 105, u32::MAX])),
        };
        Term { bits, tail }
    }

    fn eqn(&mut self, functions: usize, theorems: usize) -> Eqn {
        if functions > 0 && (theorems == 0 || self.below(2) == 0) {
            Eqn::Fn(self.below(functions) as u32, self.pick(&[Case::E, Case::Zero, Case::One]))
        } else {
            Eqn::Thm(self.below(theorems) as u32)
        }
    }

    /// Any program that has a text, whether its proofs are right or not.
    pub fn named(&mut self, commands: usize) -> Named {
        // What the commands are, so that they can cite anything.
        let kinds: Vec<usize> = (0..commands).map(|_| self.below(4)).collect();
        let functions = kinds.iter().filter(|&&k| k == 0).count();
        let theorems = kinds.iter().filter(|&&k| k == 1 || k == 2).count();
        let mut program = Vec::new();
        for kind in kinds {
            let term = |rng: &mut Rng| rng.term(functions, 3);
            let can_cite = functions + theorems > 0;
            let fact = |rng: &mut Rng| if can_cite && rng.below(2) == 0 {
                Fact::Eqn(rng.eqn(functions, theorems))
            } else {
                Fact::Term(rng.term(functions, 2))
            };
            program.push(match kind {
                0 => Command::Define([term(self), term(self), term(self)]),
                1 | 2 if kind == 1 || functions == 0 => {
                    let path = (0..1 + self.below(4)).map(|_| self.pick(&[Step::S, Step::A, Step::B])).collect();
                    let how = (self.below(2) == 0).then(|| self.eqn(functions, theorems));
                    Command::Rewrite(fact(self), path, how)
                }
                2 => Command::Induct(
                    self.below(functions) as u32, term(self), term(self), [fact(self), fact(self), fact(self)],
                ),
                _ if can_cite => Command::Qed(self.eqn(functions, theorems), term(self), term(self)),
                _ => continue,
            });
        }
        let mut names = |count: usize| {
            let mut names: Vec<String> = Vec::new();
            while names.len() < count {
                let name = (0..1 + self.below(6)).map(|_| self.pick(b"abefvdriqtSAB0123456789._-+*/!~<>'\"\\,;:") as char);
                let name = name.collect();
                if !names.contains(&name) {
                    names.push(name);
                }
            }
            names
        };
        let (functions, theorems) = (names(functions), names(theorems));
        let mut named = Named { program, functions, theorems, parentheses: Vec::new() };
        // Parentheses at some places. Those that there is no term for don't matter to the
        // writer, so take what the reader finds.
        named.parentheses = (0..self.below(80)).map(|_| self.below(60)).collect();
        parse(&named.write().0).expect("the model reads what it writes")
    }

    /// Tokens with other spacing, and with comments.
    pub fn laid_out(&mut self, tokens: &str) -> String {
        let mut text = String::new();
        for word in tokens.split_inclusive(' ') {
            text += self.pick(&["", "", "", "\n", "  ", "\t", "# a (comment) # f.x\n", "\n#\n\n"]);
            // The space can go before and after a parenthesis.
            let word = if ["( ", ") "].contains(&word) && self.below(2) == 0 { word.trim() } else { word };
            text += word;
            if self.below(20) == 0 {
                text += "# at the end of a line\n";
            }
        }
        text
    }
}
