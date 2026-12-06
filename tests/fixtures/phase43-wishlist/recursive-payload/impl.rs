pub enum Expr {
    Add(Box<Expr>, Box<Expr>),
    Num(i32),
}

pub fn is_num(e: Expr) -> bool {
    match e {
        Expr::Num(_) => true,
        _ => false,
    }
}
