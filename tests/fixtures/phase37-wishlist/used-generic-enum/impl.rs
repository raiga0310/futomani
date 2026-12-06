pub enum Entry<'a> {
    Text(&'a str),
    Empty,
}

pub fn is_empty(e: Entry) -> bool {
    match e {
        Entry::Empty => true,
        Entry::Text(_) => false,
    }
}
