//! Unit system support for the interpreter.
//!
//! This module provides:
//! - SI prefix decomposition and recognition
//! - Unit type validation and constraints checking
//! - Dimensional analysis for compound units
//! - Arithmetic rules for unit operations

use std::collections::HashMap;

use simple_parser::ast::{BinOp, BinaryArithmeticOp, Type, UnaryArithmeticOp, UnaryOp};

use crate::value::Value;

// Thread-local references needed by this module
use crate::interpreter::{
    BASE_UNIT_DIMENSIONS, COMPOUND_UNIT_DIMENSIONS, SI_BASE_UNITS, UNIT_FAMILY_ARITHMETIC, UNIT_FAMILY_CONVERSIONS,
    UNIT_SUFFIX_TO_FAMILY, USER_SI_BASE_UNITS, USER_UNIT_SUFFIX_TO_FAMILY,
};

/// SI prefix definitions: (prefix_char, multiplier)
/// Standard SI prefixes from yotta (10^24) to yocto (10^-24)
pub(crate) const SI_PREFIXES: &[(&str, f64)] = &[
    ("Y", 1e24),  // yotta
    ("Z", 1e21),  // zetta
    ("E", 1e18),  // exa
    ("P", 1e15),  // peta
    ("T", 1e12),  // tera
    ("G", 1e9),   // giga
    ("M", 1e6),   // mega
    ("k", 1e3),   // kilo
    ("h", 1e2),   // hecto
    ("da", 1e1),  // deca
    ("d", 1e-1),  // deci
    ("c", 1e-2),  // centi
    ("m", 1e-3),  // milli (note: conflicts with meter, handled specially)
    ("u", 1e-6),  // micro (ASCII u for µ)
    ("μ", 1e-6),  // micro (Unicode)
    ("n", 1e-9),  // nano
    ("p", 1e-12), // pico
    ("f", 1e-15), // femto
    ("a", 1e-18), // atto
    ("z", 1e-21), // zepto
    ("y", 1e-24), // yocto
];

/// Try to decompose a unit suffix into SI prefix + base unit
/// Returns (prefix_multiplier, base_suffix, family_name) if successful
pub(crate) fn decompose_si_prefix(suffix: &str) -> Option<(f64, String, String)> {
    SI_BASE_UNITS.with(|cell| {
        let base_units = cell.borrow();

        // Try each SI prefix (longest first for "da")
        for &(prefix, multiplier) in SI_PREFIXES {
            if suffix.starts_with(prefix) && suffix.len() > prefix.len() {
                let base = &suffix[prefix.len()..];

                // Special case: avoid "m" + "m" = "mm" being parsed as milli-meter
                // when "mm" might be a directly defined unit
                // Check if the full suffix is directly registered first
                if UNIT_SUFFIX_TO_FAMILY.with(|c| c.borrow().contains_key(suffix)) {
                    return None;
                }

                // Check if base unit is registered for SI prefixes
                if let Some(family) = base_units.get(base) {
                    return Some((multiplier, base.to_string(), family.clone()));
                }
            }
        }
        None
    })
}

/// Decompose a suffix against the units the PROGRAM declared, ignoring the
/// units preloaded from the on-disk unit tree.
///
/// This is what makes `5_km` scale to 5000 after `unit length(base: f64): m = 1.0`
/// while leaving `42_km` alone in a program that declares no length family: the
/// preloaded registry has a direct `km` entry that short-circuits decomposition,
/// so the prefix multiplier was never applied (interpreter_unit.rs SI_PREFIXES;
/// only `M` worked, because `Mm` has no preloaded entry). Program-declared
/// suffixes still win outright, so `unit length(base: f64): m = 1.0, km = 1000.0`
/// keeps `km` as an exact unit rather than kilo-metre.
pub(crate) fn decompose_si_prefix_user(suffix: &str) -> Option<(f64, String, String)> {
    if USER_UNIT_SUFFIX_TO_FAMILY.with(|c| c.borrow().contains_key(suffix)) {
        return None;
    }
    USER_SI_BASE_UNITS.with(|cell| {
        let base_units = cell.borrow();
        for &(prefix, multiplier) in SI_PREFIXES {
            if suffix.starts_with(prefix) && suffix.len() > prefix.len() {
                let base = &suffix[prefix.len()..];
                if let Some(family) = base_units.get(base) {
                    return Some((multiplier, base.to_string(), family.clone()));
                }
            }
        }
        None
    })
}

/// A file-declared unit suffix, or an SI prefix on a file-declared base unit
/// (`unit length(base: f64): m = 1.0` then `5_km`): in library-unit scope.
pub(crate) fn unit_suffix_declared_in_file(suffix: &str) -> bool {
    USER_UNIT_SUFFIX_TO_FAMILY.with(|c| c.borrow().contains_key(suffix)) || decompose_si_prefix_user(suffix).is_some()
}

/// Check if a type name is a registered unit family or compound unit
/// Returns true if the type name refers to a unit type that can be used for type checking
pub(crate) fn is_unit_type(type_name: &str) -> bool {
    if matches!(
        type_name,
        "i8" | "i16"
            | "i32"
            | "i64"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "isize"
            | "usize"
            | "f32"
            | "f64"
            | "bool"
            | "text"
            | "char"
            | "nil"
    ) {
        return false;
    }
    // Check if it's a unit family (like "length", "time")
    let is_family = UNIT_FAMILY_CONVERSIONS.with(|cell| cell.borrow().contains_key(type_name));
    if is_family {
        return true;
    }
    // Check if it's a compound unit (like "velocity", "acceleration")
    if COMPOUND_UNIT_DIMENSIONS.with(|cell| cell.borrow().contains_key(type_name)) {
        return true;
    }
    // Standalone `unit Name: T` / numeric newtypes lowered to a one-field
    // `value` record class (including owner-mangled collision identities).
    RECORD_UNIT_CLASSES.with(|cell| cell.borrow().iter().any(|n| record_unit_name_matches(n, type_name)))
}

fn record_unit_name_matches(class_name: &str, expected_type: &str) -> bool {
    class_name == expected_type
        || class_name.ends_with(&format!("__{expected_type}"))
        || class_name.rsplit('.').next() == Some(expected_type)
}

fn record_unit_class_of(value: &Value) -> Option<&str> {
    let class_name = match value {
        Value::Object { class, fields } if fields.len() == 1 && fields.contains_key("value") => class.as_str(),
        Value::ClassInstance(inst) if inst.with_fields(|f| f.len() == 1 && f.contains_key("value")) => inst.class(),
        _ => return None,
    };
    is_record_unit_class(class_name).then_some(class_name)
}

/// Validate that a value matches a unit type annotation
/// Returns Ok(()) if valid, Err with message if invalid
///
/// Acceptance rules (in order):
///  1. exact match on suffix (e.g. expected `kmph`, value suffix `kmph`)
///  2. exact match on family (e.g. expected `velocity`, value family `velocity`)
///  3. suffix-to-family alias (expected is a family the suffix belongs to)
///  4. dimension equivalence: expected and actual share the same dim signature
///     (e.g. expected `kmph`, value is `mps` → both are `{length:1, time:-1}`).
///     This relaxation supports composite-result expressions like `100_km / 2_h`
///     being passed where a sibling composite is declared.
pub(crate) fn validate_unit_type(value: &Value, expected_type: &str) -> Result<(), String> {
    // Lazily seed the unit registry so suffix/family/dim lookups see all
    // catalog-declared units, not just the ones touched via `use unit.*` imports.
    crate::units::ensure_loaded();

    match value {
        Value::Unit { family, suffix, .. } => {
            // Rule 1: exact suffix match (literal-suffix form, e.g. `kmph`).
            if suffix.as_str() == expected_type {
                return Ok(());
            }

            // Rule 2: exact family match (e.g. expected `velocity`).
            let actual_family = family.as_ref().map(|s| s.as_str()).unwrap_or(suffix.as_str());
            if actual_family == expected_type {
                return Ok(());
            }

            // Rule 3: suffix-to-family alias.
            let suffix_family = UNIT_SUFFIX_TO_FAMILY.with(|cell| cell.borrow().get(suffix).cloned());
            if suffix_family.as_deref() == Some(expected_type) {
                return Ok(());
            }

            // Rule 4: dimension equivalence — accept any unit with the same
            // dimensional signature as the expected unit. This lets
            // `100_km / 2_h` (a `mps`/composite) satisfy a `kmph` parameter.
            let expected_dim = get_unit_dimension(expected_type);
            let actual_dim = get_unit_dimension(suffix).or_else(|| get_unit_dimension(actual_family));
            if let (Some(exp), Some(act)) = (expected_dim, actual_dim) {
                if exp.exponents == act.exponents && !exp.exponents.is_empty() {
                    return Ok(());
                }
            }

            Err(format!(
                "expected unit type '{}', got '{}' (family: {})",
                expected_type, suffix, actual_family
            ))
        }
        v if record_unit_class_of(v).is_some_and(|c| record_unit_name_matches(c, expected_type)) => Ok(()),
        v if record_unit_class_of(v).is_some() => Err(format!(
            "expected unit type '{}', got '{}'",
            expected_type,
            record_unit_class_of(v).unwrap_or("<unknown>")
        )),
        _ => Err(format!(
            "expected unit type '{}', got non-unit value of type '{}'",
            expected_type,
            value.type_name()
        )),
    }
}

/// Validate unit type constraints (range bounds, overflow behavior)
/// Returns Ok(value) with potentially modified value (for saturate/wrap), Err for checked mode violations
pub(crate) fn validate_unit_constraints(
    value: Value,
    unit_name: &str,
    constraints: &simple_parser::ast::UnitReprConstraints,
) -> Result<Value, String> {
    // Extract the numeric value from the Unit
    let inner_value = match &value {
        Value::Unit { value: inner, .. } => inner.as_ref(),
        Value::Int(n) => return validate_int_constraints(*n, unit_name, constraints).map(Value::Int),
        Value::Float(f) => return validate_float_constraints(*f, unit_name, constraints).map(Value::Float),
        _ => return Ok(value), // Non-numeric types pass through unchanged
    };

    // Get the numeric value for range checking
    let numeric = match inner_value {
        Value::Int(n) => *n as f64,
        Value::Float(f) => *f,
        _ => return Ok(value), // Non-numeric inner types pass through
    };

    // Check range constraints if present
    if let Some((min, max)) = constraints.range {
        let min_f = min as f64;
        let max_f = max as f64;

        if numeric < min_f || numeric > max_f {
            match constraints.overflow {
                simple_parser::ast::OverflowBehavior::Checked | simple_parser::ast::OverflowBehavior::Default => {
                    return Err(format!(
                        "unit '{}' value {} out of range [{}, {}]",
                        unit_name, numeric, min, max
                    ));
                }
                simple_parser::ast::OverflowBehavior::Saturate => {
                    // Clamp to range bounds
                    let clamped = if numeric < min_f { min_f } else { max_f };
                    return Ok(clamp_unit_value(value, clamped));
                }
                simple_parser::ast::OverflowBehavior::Wrap => {
                    // Wrap around using modulo
                    let range = max_f - min_f + 1.0;
                    let wrapped = min_f + ((numeric - min_f).rem_euclid(range));
                    return Ok(clamp_unit_value(value, wrapped));
                }
            }
        }
    }

    Ok(value)
}

/// Apply constraints to an integer value
fn validate_int_constraints(
    value: i64,
    unit_name: &str,
    constraints: &simple_parser::ast::UnitReprConstraints,
) -> Result<i64, String> {
    if let Some((min, max)) = constraints.range {
        if value < min || value > max {
            match constraints.overflow {
                simple_parser::ast::OverflowBehavior::Checked | simple_parser::ast::OverflowBehavior::Default => {
                    return Err(format!(
                        "unit '{}' value {} out of range [{}, {}]",
                        unit_name, value, min, max
                    ));
                }
                simple_parser::ast::OverflowBehavior::Saturate => {
                    return Ok(value.clamp(min, max));
                }
                simple_parser::ast::OverflowBehavior::Wrap => {
                    let range = max - min + 1;
                    return Ok(min + ((value - min).rem_euclid(range)));
                }
            }
        }
    }
    Ok(value)
}

/// Apply constraints to a float value
fn validate_float_constraints(
    value: f64,
    unit_name: &str,
    constraints: &simple_parser::ast::UnitReprConstraints,
) -> Result<f64, String> {
    if let Some((min, max)) = constraints.range {
        let min_f = min as f64;
        let max_f = max as f64;
        if value < min_f || value > max_f {
            match constraints.overflow {
                simple_parser::ast::OverflowBehavior::Checked | simple_parser::ast::OverflowBehavior::Default => {
                    return Err(format!(
                        "unit '{}' value {} out of range [{}, {}]",
                        unit_name, value, min, max
                    ));
                }
                simple_parser::ast::OverflowBehavior::Saturate => {
                    return Ok(value.clamp(min_f, max_f));
                }
                simple_parser::ast::OverflowBehavior::Wrap => {
                    let range = max_f - min_f + 1.0;
                    return Ok(min_f + ((value - min_f).rem_euclid(range)));
                }
            }
        }
    }
    Ok(value)
}

/// Helper to create a new Unit value with clamped inner value
fn clamp_unit_value(original: Value, new_numeric: f64) -> Value {
    match original {
        Value::Unit {
            value: inner,
            suffix,
            family,
        } => {
            let new_inner = match inner.as_ref() {
                Value::Int(_) => Value::Int(new_numeric as i64),
                Value::Float(_) => Value::Float(new_numeric),
                _ => *inner,
            };
            Value::Unit {
                value: Box::new(new_inner),
                suffix,
                family,
            }
        }
        _ => original,
    }
}

/// Represents a physical dimension as exponents of base units
/// e.g., velocity = length^1 * time^-1 is represented as {length: 1, time: -1}
#[derive(Debug, Clone, Default, PartialEq)]
pub(crate) struct Dimension {
    /// Maps base unit name -> exponent
    pub exponents: HashMap<String, i32>,
}

impl Dimension {
    /// Create a new dimension from a single base unit with exponent 1
    pub fn base(name: &str) -> Self {
        let mut exponents = HashMap::new();
        exponents.insert(name.to_string(), 1);
        Dimension { exponents }
    }

    /// Multiply two dimensions (add exponents)
    pub fn mul(&self, other: &Dimension) -> Dimension {
        let mut result = self.exponents.clone();
        for (unit, exp) in &other.exponents {
            *result.entry(unit.clone()).or_insert(0) += exp;
        }
        // Remove zero exponents
        result.retain(|_, v| *v != 0);
        Dimension { exponents: result }
    }

    /// Divide two dimensions (subtract exponents)
    pub fn div(&self, other: &Dimension) -> Dimension {
        let mut result = self.exponents.clone();
        for (unit, exp) in &other.exponents {
            *result.entry(unit.clone()).or_insert(0) -= exp;
        }
        // Remove zero exponents
        result.retain(|_, v| *v != 0);
        Dimension { exponents: result }
    }

    /// Raise dimension to a power (multiply all exponents)
    pub fn pow(&self, power: i32) -> Dimension {
        let mut result = HashMap::new();
        for (unit, exp) in &self.exponents {
            let new_exp = exp * power;
            if new_exp != 0 {
                result.insert(unit.clone(), new_exp);
            }
        }
        Dimension { exponents: result }
    }

    /// Check if this dimension is dimensionless (all exponents are zero)
    pub fn is_dimensionless(&self) -> bool {
        self.exponents.is_empty()
    }

    /// Convert a UnitExpr AST to a Dimension
    pub fn from_unit_expr(expr: &simple_parser::ast::UnitExpr) -> Self {
        use simple_parser::ast::UnitExpr;
        match expr {
            UnitExpr::Base(name) => {
                // Look up if this is a known dimension, otherwise treat as base
                BASE_UNIT_DIMENSIONS.with(|cell| {
                    cell.borrow()
                        .get(name)
                        .cloned()
                        .unwrap_or_else(|| Dimension::base(name))
                })
            }
            UnitExpr::Mul(left, right) => {
                let left_dim = Dimension::from_unit_expr(left);
                let right_dim = Dimension::from_unit_expr(right);
                left_dim.mul(&right_dim)
            }
            UnitExpr::Div(left, right) => {
                let left_dim = Dimension::from_unit_expr(left);
                let right_dim = Dimension::from_unit_expr(right);
                left_dim.div(&right_dim)
            }
            UnitExpr::Pow(base, power) => {
                let base_dim = Dimension::from_unit_expr(base);
                base_dim.pow(*power)
            }
        }
    }
}

/// Look up the dimension for a unit family name
pub(crate) fn get_unit_dimension(family: &str) -> Option<Dimension> {
    // First check compound units
    let compound = COMPOUND_UNIT_DIMENSIONS.with(|cell| cell.borrow().get(family).cloned());
    if compound.is_some() {
        return compound;
    }
    // Then check base units
    BASE_UNIT_DIMENSIONS.with(|cell| cell.borrow().get(family).cloned())
}

/// Canonical priority for composite-symbol selection when several composites
/// share a dimension signature (e.g. `mps`, `kmph`, `mph`, `fps`, `ft_per_s`,
/// `knot`, `c_light`, `mach` all match `{length:1, time:-1}`). The first
/// symbol in this list that also appears in `COMPOUND_UNIT_DIMENSIONS` is
/// returned. Otherwise we fall through to lex-sorted order so the result is
/// at least deterministic across runs.
pub(crate) const COMPOUND_PRIORITY: &[&str] = &[
    // velocity
    "mps", "kmph", "mph", "fps", "knot", // energy
    "J", "Wh", "kWh", "cal", "BTU", // power
    "W", "kW", "hp", // pressure
    "Pa", "kPa", "bar", "atm", "psi", // frequency
    "Hz", "kHz", "MHz", "GHz", "rpm", "bpm", // area / volume
    "m2", "m3",
];

/// Find a compound unit name that matches the given dimension.
///
/// Iteration over `COMPOUND_UNIT_DIMENSIONS` (a `HashMap`) is non-deterministic,
/// so when several composites share a dimension signature the picked symbol
/// would otherwise change run-to-run. We resolve that two ways:
///   1. Walk `COMPOUND_PRIORITY` first and return the highest-priority match.
///   2. Fall back to lexicographic order of the keys for stable behaviour
///      with composites the priority list does not yet cover.
pub(crate) fn find_compound_unit_for_dimension(dim: &Dimension) -> Option<String> {
    COMPOUND_UNIT_DIMENSIONS.with(|cell| {
        let map = cell.borrow();

        // Priority pass: prefer canonical SI/common composites.
        for sym in COMPOUND_PRIORITY {
            if let Some(unit_dim) = map.get(*sym) {
                if unit_dim == dim {
                    return Some((*sym).to_string());
                }
            }
        }

        // Deterministic fallback: lex-sorted iteration.
        let mut candidates: Vec<&String> = map
            .iter()
            .filter_map(|(name, unit_dim)| if unit_dim == dim { Some(name) } else { None })
            .collect();
        candidates.sort();
        candidates.first().map(|s| (*s).to_string())
    })
}

/// Stores arithmetic rules for a unit family
#[derive(Debug, Clone, Default)]
pub(crate) struct UnitArithmeticRules {
    /// Binary rules: (op, operand_type) -> result_type
    pub binary_rules: Vec<(BinaryArithmeticOp, String, String)>,
    /// Unary rules: op -> result_type
    pub unary_rules: Vec<(UnaryArithmeticOp, String)>,
}

/// Convert a Type to a family name string (for arithmetic rule storage)
pub(crate) fn type_to_family_name(ty: &Type) -> String {
    match ty {
        Type::Simple(name) => name.clone(),
        Type::Generic { name, .. } => name.clone(),
        _ => format!("{:?}", ty), // Fallback for complex types
    }
}

/// Check if a binary operation is allowed between two unit values
/// Returns Ok(result_family) if allowed, Err with error message if not
pub(crate) fn check_unit_binary_op(left_family: &str, right_family: &str, op: BinOp) -> Result<Option<String>, String> {
    // Lazily seed the thread-local unit catalog (BASE_UNIT_DIMENSIONS,
    // COMPOUND_UNIT_DIMENSIONS, etc.) from `src/unit/simple-lang/`. This
    // enables dimension-signature → composite-name lookup (e.g. `km / h`
    // folding to `kmph`) without requiring a `use unit.*` side effect.
    crate::units::ensure_loaded();

    // Convert BinOp to BinaryArithmeticOp
    let arith_op = match op {
        BinOp::Add => BinaryArithmeticOp::Add,
        BinOp::Sub => BinaryArithmeticOp::Sub,
        BinOp::Mul => BinaryArithmeticOp::Mul,
        BinOp::Div => BinaryArithmeticOp::Div,
        BinOp::Mod => BinaryArithmeticOp::Mod,
        // Comparison ops are always allowed between same-family units
        BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::Gt | BinOp::LtEq | BinOp::GtEq => {
            if left_family == right_family {
                return Ok(None); // Returns bool, not a unit
            } else {
                return Err(format!(
                    "Cannot compare '{}' and '{}' - different unit families",
                    left_family, right_family
                ));
            }
        }
        // Other ops not applicable to units
        _ => return Ok(None),
    };

    // Look up arithmetic rules for the left operand's family
    UNIT_FAMILY_ARITHMETIC.with(|cell| {
        let rules = cell.borrow();
        if let Some(family_rules) = rules.get(left_family) {
            // This family has explicit rules - enforce them strictly
            // Check if there's a rule allowing this operation
            for (rule_op, operand_type, result_type) in &family_rules.binary_rules {
                if *rule_op == arith_op && operand_type == right_family {
                    return Ok(Some(result_type.clone()));
                }
            }
            // No rule found for this operation
            Err(format!(
                "Operation '{:?}' not allowed: '{}' has no rule for '{:?}({}) -> ?'",
                op, left_family, arith_op, right_family
            ))
        } else {
            // No arithmetic rules defined for this family
            // For add/sub: require same family (permissive mode for ad-hoc units)
            // For mul/div: use dimensional analysis to compute result
            match arith_op {
                BinaryArithmeticOp::Add | BinaryArithmeticOp::Sub => {
                    if left_family == right_family {
                        // Same family - allow and return the same family
                        Ok(Some(left_family.to_string()))
                    } else {
                        Err(format!(
                            "Cannot perform {:?} between '{}' and '{}' - different unit families",
                            op, left_family, right_family
                        ))
                    }
                }
                BinaryArithmeticOp::Mul | BinaryArithmeticOp::Div => {
                    // Dimensional analysis: compute the resulting dimension
                    let left_dim = get_unit_dimension(left_family).unwrap_or_else(|| Dimension::base(left_family));
                    let right_dim = get_unit_dimension(right_family).unwrap_or_else(|| Dimension::base(right_family));

                    let result_dim = if arith_op == BinaryArithmeticOp::Mul {
                        left_dim.mul(&right_dim)
                    } else {
                        left_dim.div(&right_dim)
                    };

                    // Look up if there's a known compound unit for this dimension
                    if result_dim.is_dimensionless() {
                        // Result is dimensionless (e.g., length / length)
                        Ok(None) // Returns a plain number, not a unit
                    } else if let Some(compound_name) = find_compound_unit_for_dimension(&result_dim) {
                        // Found a matching compound unit
                        Ok(Some(compound_name))
                    } else {
                        // No matching compound unit - return a dimension string representation
                        let dim_str = format!("{:?}", result_dim.exponents);
                        Ok(Some(dim_str))
                    }
                }
                BinaryArithmeticOp::Mod => {
                    // Modulo only works with same family
                    if left_family == right_family {
                        Ok(Some(left_family.to_string()))
                    } else {
                        Err(format!(
                            "Cannot perform {:?} between '{}' and '{}' - different unit families",
                            op, left_family, right_family
                        ))
                    }
                }
            }
        }
    })
}

/// Check if a unary operation is allowed for a unit value
/// Returns Ok(result_family) if allowed, Err with error message if not
pub(crate) fn check_unit_unary_op(family: &str, op: UnaryOp) -> Result<Option<String>, String> {
    // Convert UnaryOp to UnaryArithmeticOp
    let arith_op = match op {
        UnaryOp::Neg => UnaryArithmeticOp::Neg,
        // Other unary ops not handled as arithmetic
        _ => return Ok(None),
    };

    // Look up arithmetic rules for the family
    UNIT_FAMILY_ARITHMETIC.with(|cell| {
        let rules = cell.borrow();
        if let Some(family_rules) = rules.get(family) {
            // This family has explicit rules - enforce them strictly
            // Check if there's a rule allowing this operation
            for (rule_op, result_type) in &family_rules.unary_rules {
                if *rule_op == arith_op {
                    return Ok(Some(result_type.clone()));
                }
            }
            // No rule found for this operation
            Err(format!("Operation '{:?}' not allowed for unit family '{}'", op, family))
        } else {
            // No arithmetic rules defined for this family
            // Allow negation by default (permissive mode for ad-hoc units)
            Ok(Some(family.to_string()))
        }
    })
}

/// Register a `unit family(...)` declaration in the interpreter's thread-local
/// unit registries.
///
/// Shared by the module-level declaration pass (`interpreter_eval`) and the
/// block statement executor (`interpreter/node_exec`). Before this existed only
/// the module-level pass registered anything, so a `unit` declared inside a
/// `describe`/`it` block (the shape every spec uses) was invisible and literals
/// fell back to the preloaded on-disk unit tree.
pub(crate) fn register_unit_family_locals(uf: &simple_parser::ast::UnitFamilyDef) {
    // Redeclaring a family REPLACES it: drop the suffixes a previous
    // declaration of the same family name registered. Without this, a spec
    // that declares `unit length(base: f64): m = 1.0, km = 1000.0` in one
    // example and `unit length(base: f64): m = 1.0` in another leaves the
    // stale `km` entry behind, and the second example's `5_km` is then read as
    // an exact unit instead of kilo-metre — an order-dependent result.
    UNIT_SUFFIX_TO_FAMILY.with(|cell| {
        cell.borrow_mut().retain(|_, family| family != &uf.name);
    });
    USER_UNIT_SUFFIX_TO_FAMILY.with(|cell| {
        cell.borrow_mut().retain(|_, family| family != &uf.name);
    });
    SI_BASE_UNITS.with(|cell| {
        cell.borrow_mut().retain(|_, family| family != &uf.name);
    });
    USER_SI_BASE_UNITS.with(|cell| {
        cell.borrow_mut().retain(|_, family| family != &uf.name);
    });
    let mut conversions = HashMap::new();
    for variant in &uf.variants {
        conversions.insert(variant.suffix.clone(), variant.factor);
        UNIT_SUFFIX_TO_FAMILY.with(|cell| {
            cell.borrow_mut().insert(variant.suffix.clone(), uf.name.clone());
        });
        USER_UNIT_SUFFIX_TO_FAMILY.with(|cell| {
            cell.borrow_mut().insert(variant.suffix.clone(), uf.name.clone());
        });
    }
    UNIT_FAMILY_CONVERSIONS.with(|cell| {
        cell.borrow_mut().insert(uf.name.clone(), conversions);
    });
    BASE_UNIT_DIMENSIONS.with(|cell| {
        cell.borrow_mut().insert(uf.name.clone(), Dimension::base(&uf.name));
    });
    for variant in &uf.variants {
        if (variant.factor - 1.0).abs() < f64::EPSILON {
            SI_BASE_UNITS.with(|cell| {
                cell.borrow_mut().insert(variant.suffix.clone(), uf.name.clone());
            });
            USER_SI_BASE_UNITS.with(|cell| {
                cell.borrow_mut().insert(variant.suffix.clone(), uf.name.clone());
            });
            break;
        }
    }
}

/// Register a standalone `unit Name: T as sfx` declaration's suffix.
pub(crate) fn register_standalone_unit_locals(u: &simple_parser::ast::UnitDef) {
    if u.suffix.is_empty() {
        return;
    }
    UNIT_SUFFIX_TO_FAMILY.with(|cell| {
        cell.borrow_mut().insert(u.suffix.clone(), u.name.clone());
    });
    USER_UNIT_SUFFIX_TO_FAMILY.with(|cell| {
        cell.borrow_mut().insert(u.suffix.clone(), u.name.clone());
    });
}

/// Suffix of a program-declared standalone `unit Name: T as sfx`, or `None`
/// when `name` is not such a unit. Family units (several suffixes mapping to
/// one family name) are not standalone and also yield `None`.
pub(crate) fn standalone_unit_suffix(name: &str) -> Option<String> {
    USER_UNIT_SUFFIX_TO_FAMILY.with(|cell| {
        let map = cell.borrow();
        let mut found: Option<String> = None;
        for (sfx, fam) in map.iter() {
            if fam == name {
                if found.is_some() {
                    return None;
                }
                found = Some(sfx.clone());
            }
        }
        found
    })
}

/// Build a standalone unit value from a primitive: `Name(raw)` / `raw as Name`.
/// Produces the same `Value::Unit` a `raw_sfx` literal does. A value already of
/// this unit passes through; any non-numeric value is a type error.
/// Bug: unit_from_primitive_construction_unsupported_runtime_2026-11-15.
pub(crate) fn construct_standalone_unit(name: &str, suffix: &str, val: Value) -> Result<Value, String> {
    match val {
        Value::Unit { ref family, .. } if family.as_deref() == Some(name) => Ok(val),
        Value::Int(_) | Value::UInt { .. } | Value::Float(_) | Value::Float32(_) => Ok(Value::Unit {
            value: Box::new(val),
            suffix: suffix.to_string(),
            family: Some(name.to_string()),
        }),
        other => Err(format!(
            "type mismatch: cannot construct unit {} from {}",
            name,
            other.type_name()
        )),
    }
}

thread_local! {
    /// Names of the synthesized one-field `value` record classes made by `unit Name: T`
    /// and numeric `newtype`. Ordinary classes that merely have a single `value`
    /// field (e.g. `ByteSize`, which has methods) are NOT in this set, so they never
    /// auto-unwrap to a scalar or take part in unit arithmetic rules.
    static RECORD_UNIT_CLASSES: std::cell::RefCell<std::collections::HashSet<String>> =
        std::cell::RefCell::new(std::collections::HashSet::new());
}

/// Record that `name` is a `unit`/numeric-`newtype` record class.
pub(crate) fn register_record_unit_class(name: &str) {
    RECORD_UNIT_CLASSES.with(|s| {
        s.borrow_mut().insert(name.to_string());
    });
}

/// True when `name` was registered by `register_record_unit_class`.
pub(crate) fn is_record_unit_class(name: &str) -> bool {
    RECORD_UNIT_CLASSES.with(|s| s.borrow().contains(name))
}

/// Canonical `unit Name: T [as suffix]` is also a constructible one-field
/// record `Name { value: T }` (same lowering as numeric `newtype`). Multi-base
/// (`str | u32`) wrappers are literal-suffix only and yield `None`.
pub(crate) fn unit_constructor_class(u: &simple_parser::ast::UnitDef) -> Option<simple_parser::ast::ClassDef> {
    use simple_parser::ast::{ClassDef, Field, Mutability, Visibility};
    if u.base_types.len() != 1 {
        return None;
    }
    let field = Field {
        span: u.span,
        name: "value".to_string(),
        ty: u.base_types[0].clone(),
        default: None,
        mutability: Mutability::Immutable,
        visibility: Visibility::Public,
        bit_width: None,
    };
    Some(ClassDef {
        span: u.span,
        name: u.name.clone(),
        generic_params: Vec::new(),
        where_clause: vec![],
        fields: vec![field],
        methods: vec![],
        parent: None,
        visibility: u.visibility,
        effects: Vec::new(),
        attributes: Vec::new(),
        doc_comment: None,
        invariant: None,
        macro_invocations: vec![],
        mixins: vec![],
        is_generic_template: false,
        specialization_of: None,
        type_bindings: HashMap::new(),
        is_value_type: false,
    })
}

#[cfg(test)]
mod standalone_unit_ctor_tests {
    use super::*;

    fn declare(name: &str, suffix: &str) {
        USER_UNIT_SUFFIX_TO_FAMILY.with(|cell| {
            cell.borrow_mut().insert(suffix.to_string(), name.to_string());
        });
    }

    #[test]
    fn standalone_unit_wraps_int_and_float() {
        declare("FreeBytesT", "fbytes_t");
        declare("RatioT", "ratio_t");
        let sfx = standalone_unit_suffix("FreeBytesT").expect("registered");
        match construct_standalone_unit("FreeBytesT", &sfx, Value::Int(5)).unwrap() {
            Value::Unit { value, suffix, family } => {
                assert!(matches!(*value, Value::Int(5)));
                assert_eq!(suffix, "fbytes_t");
                assert_eq!(family.as_deref(), Some("FreeBytesT"));
            }
            other => panic!("expected unit, got {}", other.type_name()),
        }
        let r = standalone_unit_suffix("RatioT").unwrap();
        assert!(matches!(construct_standalone_unit("RatioT", &r, Value::Float(0.5)), Ok(Value::Unit { .. })));
    }

    #[test]
    fn non_unit_name_is_not_a_standalone_unit() {
        assert!(standalone_unit_suffix("NotAUnitName").is_none());
    }

    #[test]
    fn record_unit_is_a_unit_type_and_rejects_bool() {
        register_record_unit_class("Count");
        assert!(is_unit_type("Count"));
        let mut fields = std::collections::HashMap::new();
        fields.insert("value".to_string(), Value::Int(5));
        let count = Value::Object {
            class: "Count".to_string(),
            fields: std::sync::Arc::new(fields),
        };
        assert!(validate_unit_type(&count, "Count").is_ok());
        let err = validate_unit_type(&Value::Bool(false), "Count").unwrap_err();
        assert_eq!(err, "expected unit type 'Count', got non-unit value of type 'bool'");
    }

    #[test]
    fn non_numeric_raw_is_rejected() {
        declare("FreeBytesR", "fbytes_r");
        let err = construct_standalone_unit("FreeBytesR", "fbytes_r", Value::text("x")).unwrap_err();
        assert!(err.contains("cannot construct unit FreeBytesR"), "{err}");
    }

    #[test]
    fn si_prefix_on_file_declared_base_counts_as_declared() {
        USER_SI_BASE_UNITS.with(|c| c.borrow_mut().insert("m".to_string(), "length".to_string()));
        assert!(unit_suffix_declared_in_file("km"));
        assert!(unit_suffix_declared_in_file("mm"));
        assert!(!unit_suffix_declared_in_file("kmph_not_declared"));
        crate::units::scope::unit_scope_reset();
        assert_eq!(crate::units::scope::unit_suffix_scope_error("km", unit_suffix_declared_in_file("km")), None);
        USER_SI_BASE_UNITS.with(|c| c.borrow_mut().remove("m"));
    }
}
