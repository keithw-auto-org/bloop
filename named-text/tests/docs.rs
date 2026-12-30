//! Whether `lib/layer.md` is right about what can be checked.

#[test]
fn the_example_in_layer_md() {
    let page = include_str!("../lib/layer.md");
    let example = page.split("```\n").nth(1).unwrap();
    assert_eq!(example, include_str!("examples/append_associative.txt"));
}
