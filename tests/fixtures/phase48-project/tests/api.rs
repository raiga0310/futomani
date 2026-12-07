use phase48_project::logic::{is_origin, is_word, is_word_reexported};
use phase48_project::types::{Point, Tok};

#[test]
fn word_cases() {
    assert!(is_word(Tok::Word("a".to_string())));
    assert!(!is_word(Tok::Eof));
}

#[test]
fn origin_cases() {
    assert!(is_origin(Point { x: 0, y: 0 }));
    assert!(!is_origin(Point { x: 1, y: 0 }));
    assert!(!is_origin(Point { x: 0, y: 1 }));
}

#[test]
fn reexported_cases() {
    assert!(is_word_reexported(Tok::Word("a".to_string())));
    assert!(!is_word_reexported(Tok::Eof));
}
