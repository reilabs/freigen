use std::fmt;

/// A position in the source, 1-based.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    pub line: u32,
    pub col: u32,
}

impl fmt::Display for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// A reading or typing error: where it is, the variable whose binding it is
/// in (the innermost `let`, definition or parameter), and what is wrong.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[error("{span}: {}{msg}", match var { Some(v) => format!("in `{v}`: "), None => String::new() })]
pub struct Error {
    pub span: Span,
    pub var: Option<String>,
    pub msg: String,
}

impl Error {
    pub(crate) fn at(span: Span, var: Option<String>, msg: impl Into<String>) -> Error {
        Error { span, var, msg: msg.into() }
    }
}
