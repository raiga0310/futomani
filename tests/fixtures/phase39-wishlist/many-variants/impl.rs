pub enum Token {
    LeftParen,
    RightParen,
    LeftBrace,
    RightBrace,
    Comma,
    Dot,
    Minus,
    Plus,
    Semicolon,
    Slash,
    Star,
    Eof,
}

pub fn is_operator(t: Token) -> bool {
    t == Token::Minus || t == Token::Plus || t == Token::Slash || t == Token::Star
}
