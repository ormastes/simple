//! Lexical reads made by the math evaluator inside a Simple closure.
use super::ast::MathExpr;

pub(super) fn visit_free_names(expr: &MathExpr, mut visit: impl FnMut(&str)) {
    walk(expr, &mut Vec::new(), &mut visit);
}

fn walk<'a>(expr: &'a MathExpr, bound: &mut Vec<&'a str>, visit: &mut impl FnMut(&str)) {
    use MathExpr::*;
    match expr {
        Int(_) | Float(_) => {}
        Var(name) => {
            if !bound.contains(&name.as_str()) {
                visit(name);
            }
        }
        Array(items) | App(_, items) => {
            for item in items {
                walk(item, bound, visit);
            }
        }
        Neg(inner) | Abs(inner) | Group(inner) => walk(inner, bound, visit),
        Add(a, b) | Sub(a, b) | Mul(a, b) | MatMul(a, b) | Div(a, b) | Pow(a, b) | Mod(a, b)
        | Subscript(a, b) | Eq(a, b) | Neq(a, b) | Lt(a, b) | Le(a, b) | Gt(a, b) | Ge(a, b)
        | Approx(a, b) => {
            walk(a, bound, visit);
            walk(b, bound, visit);
        }
        Slice { start, end } => {
            for limit in [start, end].into_iter().flatten() {
                walk(limit, bound, visit);
            }
        }
        Sum { var, range, body } | Prod { var, range, body } | Integral { var, range, body } => {
            // The evaluator resolves both limits in the outer scope.
            walk(&range.start, bound, visit);
            walk(&range.end, bound, visit);
            bound.push(var);
            walk(body, bound, visit);
            bound.pop();
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn math_capture_distinguishes_range_inputs_from_bound_variables() {
        use super::MathExpr::{Add, Sum, Var};
        use super::super::ast::Range;
        let var = |name: &str| Var(name.to_owned());
        let expression = Sum {
            var: "i".to_owned(),
            range: Box::new(Range::new(var("i"), var("limit"))),
            body: Box::new(Add(Box::new(var("x")), Box::new(var("i")))),
        };
        let mut names = Vec::new();
        super::visit_free_names(&expression, |name| names.push(name.to_owned()));
        assert_eq!(names, ["i", "limit", "x"]);
    }
}
