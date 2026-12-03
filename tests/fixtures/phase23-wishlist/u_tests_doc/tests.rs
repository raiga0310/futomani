//! Tests for the classifier.

use std::cmp::Ordering;

#[test]
fn teen_cases() {
    assert!(!is_teen(12));
    assert!(is_teen(13));
    assert!(is_teen(19));
    assert!(!is_teen(20));
}
