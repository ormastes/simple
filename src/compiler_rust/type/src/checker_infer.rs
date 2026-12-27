impl TypeChecker {
    pub fn infer_expr(&mut self, expr: &Expr) -> Result<Type, TypeError> {
        match expr {
            Expr::Integer(_) => Ok(Type::Int),
            Expr::Float(_) => Ok(Type::Float),
            Expr::String(_) => Ok(Type::Str),
            Expr::FString { parts, .. } => {
                use simple_parser::ast::FStringPart;
                for part in parts {
                    let e_opt = match part {
                        FStringPart::Expr(e) | FStringPart::DebugExpr(e) => Some(e),
                        _ => None,
                    };
                    if let Some(e) = e_opt {
                        // For template strings, allow undefined identifiers in placeholders
                        // This enables template.with {...} pattern where placeholders are
                        // names, not variable references
                        match self.infer_expr(e) {
                            Ok(_) => {}
                            Err(TypeError::Undefined(_)) => {
                                // Ignore undefined identifier errors in FString placeholders
                                // These will be provided via .with method
                            }
                            Err(other) => return Err(other),
                        }
                    }
                }
                Ok(Type::Str)
            }
            Expr::Bool(_) => Ok(Type::Bool),
            Expr::Nil => Ok(Type::Nil),
            Expr::Identifier(name) => {
                // Handle SFFI calls: @rt_function_name - strip @ prefix for lookup
                let lookup_name = name.strip_prefix('@').unwrap_or(name);
                self.env
                    .get(lookup_name)
                    .cloned()
                    .ok_or_else(|| TypeError::Undefined(format!("undefined identifier: {}", name)))
            }
            Expr::MacroInvocation { name, args } => {
                for arg in args {
                    let simple_parser::ast::MacroArg::Expr(expr) = arg;
                    let _ = self.infer_expr(expr)?;
                }
                if !self.available_macros.contains(name) {
                    return Err(TypeError::Other(format!("macro '{}' must be defined before use", name)));
                }
                let macro_def = self
                    .macros
                    .get(name)
                    .cloned()
                    .ok_or_else(|| TypeError::Undefined(format!("undefined macro: {}", name)))?;
                let const_bindings = self.build_macro_const_bindings(&macro_def, args);
                self.apply_macro_intros(&macro_def, &const_bindings)?;
                Ok(self.macro_return_type(&macro_def))
            }
            Expr::Binary { left, right, op } => {
                let left_ty = self.infer_expr(left)?;
                let right_ty = self.infer_expr(right)?;

                match op {
                    // Arithmetic operators: both operands should be numeric, result is numeric
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod | BinOp::Pow | BinOp::MatMul => {
                        // Simple Math #1930-#1939: matrix multiplication
                        // Unify operands to ensure they're compatible
                        let _ = self.unify(&left_ty, &right_ty);
                        Ok(self.resolve(&left_ty))
                    }
                    // Comparison operators: result is always Bool
                    BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::LtEq | BinOp::Gt | BinOp::GtEq => {
                        // Operands should be comparable (same type)
                        let _ = self.unify(&left_ty, &right_ty);
                        Ok(Type::Bool)
                    }
                    // Logical operators: both operands should be Bool, result is Bool
                    BinOp::And | BinOp::Or | BinOp::AndSuspend | BinOp::OrSuspend => {
                        let _ = self.unify(&left_ty, &Type::Bool);
                        let _ = self.unify(&right_ty, &Type::Bool);
                        Ok(Type::Bool)
                    }
                    // Bitwise operators: both operands should be Int
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::ShiftLeft | BinOp::ShiftRight => {
                        let _ = self.unify(&left_ty, &Type::Int);
                        let _ = self.unify(&right_ty, &Type::Int);
                        Ok(Type::Int)
                    }
                    // Is and In operators
                    BinOp::Is | BinOp::In | BinOp::NotIn => Ok(Type::Bool),
                    // Pipe forward: result type depends on the function being called
                    // For now, infer from function return type if available, else fresh var
                    BinOp::PipeForward => {
                        // If right is a function type, return its result type
                        if let Type::Function { ret, .. } = &right_ty {
                            Ok(ret.as_ref().clone())
                        } else {
                            // Otherwise return a fresh type variable
                            Ok(self.fresh_var())
                        }
                    }
                    // Parallel operator (// ): executes both sides in parallel
                    // Result type is typically a tuple of both results
                    BinOp::Parallel => Ok(Type::Tuple(vec![left_ty, right_ty])),
                    // Compose (>>): function composition, result is a function
                    BinOp::Compose => {
                        // f >> g creates \x: g(f(x)), result type depends on composed functions
                        Ok(self.fresh_var())
                    }
                    // LayerConnect (~>): ML layer composition
                    BinOp::LayerConnect => {
                        // l1 ~> l2 connects neural network layers
                        Ok(self.fresh_var())
                    }
                }
            }
            Expr::Unary { op, operand } => {
                use simple_parser::ast::UnaryOp;
                let operand_ty = self.infer_expr(operand)?;
                match op {
                    UnaryOp::Ref => Ok(Type::Borrow(Box::new(operand_ty))),
                    UnaryOp::RefMut => Ok(Type::BorrowMut(Box::new(operand_ty))),
                    UnaryOp::Deref => {
                        // Dereferencing a borrow gives the inner type
                        match operand_ty {
                            Type::Borrow(inner) | Type::BorrowMut(inner) => Ok(*inner),
                            Type::Unique(inner) | Type::Shared(inner) => Ok(*inner),
                            _ => Ok(operand_ty), // For other types, just pass through
                        }
                    }
                    UnaryOp::Neg => {
                        let _ = self.unify(&operand_ty, &Type::Int);
                        Ok(Type::Int)
                    }
                    UnaryOp::Not => Ok(Type::Bool),
                    UnaryOp::BitNot => {
                        let _ = self.unify(&operand_ty, &Type::Int);
                        Ok(Type::Int)
                    }
                    UnaryOp::ChannelRecv => {
                        // Channel receive: extract value type from Channel<T>
                        // Returns T when receiving from a channel
                        let resolved = self.resolve(&operand_ty);
                        match resolved {
                            Type::Generic { name, args } if name == "Channel" && !args.is_empty() => {
                                // Channel<T> -> T
                                Ok(args[0].clone())
                            }
                            Type::Named(name) if name == "Channel" => {
                                // Unparameterized Channel -> fresh type variable
                                Ok(self.fresh_var())
                            }
                            Type::Var(_) => {
                                // Type variable - create constraint that it must be Channel<T>
                                let inner = self.fresh_var();
                                let channel_ty = Type::Generic {
                                    name: "Channel".to_string(),
                                    args: vec![inner.clone()],
                                };
                                let _ = self.unify(&operand_ty, &channel_ty);
                                Ok(inner)
                            }
                            _ => {
                                // Not a channel type - return fresh var and let unification fail later
                                Ok(self.fresh_var())
                            }
                        }
                    }
                    UnaryOp::Move => {
                        // Move is a semantic marker for ownership transfer
                        // Type remains unchanged
                        Ok(operand_ty)
                    }
                }
            }
            // Builtins unless the module defines its own `share`/`weak_of`.
            Expr::Call { callee, args }
                if matches!(callee.as_ref(), Expr::Identifier(n) if n == "share" && !self.env.contains_key("share")) =>
            {
                self.infer_share_call(args)
            }
            Expr::Call { callee, args }
                if matches!(callee.as_ref(), Expr::Identifier(n) if n == "weak_of" && !self.env.contains_key("weak_of")) =>
            {
                self.infer_weak_of_call(args)
            }
            Expr::New {
                kind,
                expr: inner,
                explicit_sigil,
            } => {
                use simple_parser::ast::PointerKind;
                if !self.nogc_strict {
                    // Default mode: `new X` was never inferred before this lane.
                    return Ok(self.fresh_var());
                }
                let inner_ty = self.infer_expr(inner)?;
                // memory.md: under no-GC a bare `new X` (like a bare `T`) is unique.
                let kind = if self.nogc_strict && !*explicit_sigil { &PointerKind::Unique } else { kind };
                match kind {
                    PointerKind::Unique => Ok(Type::Unique(Box::new(inner_ty))),
                    PointerKind::Shared => Ok(Type::Shared(Box::new(inner_ty))),
                    PointerKind::Weak if self.nogc_strict => Err(TypeError::Ownership(
                        "new(-) would construct a value nothing owns; make a *T and use weak_of(s)".into(),
                    )),
                    _ => Ok(inner_ty),
                }
            }
            Expr::Call { callee, args } => {
                let callee_ty = self.infer_expr(callee)?;
                let mut arg_types = Vec::new();
                for arg in args {
                    arg_types.push(self.infer_expr(&arg.value)?);
                }
                self.check_call_ownership(callee, args, &arg_types)?;
                // If callee has a function type, use its return type
                let result_ty = self.fresh_var();
                match self.resolve(&callee_ty) {
                    Type::Function { params, ret } => {
                        // Unify argument types with parameter types
                        for (arg_ty, param_ty) in arg_types.iter().zip(params.iter()) {
                            let _ = self.unify(arg_ty, param_ty);
                        }
                        Ok(*ret)
                    }
                    Type::Bitfield(name) => {
                        if args.len() == 1 {
                            Ok(Type::Bitfield(name))
                        } else {
                            Ok(result_ty)
                        }
                    }
                    _ => Ok(result_ty),
                }
            }
            Expr::Array(items) => {
                if items.is_empty() {
                    // Empty array has unknown element type
                    let elem_ty = self.fresh_var();
                    Ok(Type::Array(Box::new(elem_ty)))
                } else {
                    // Infer element type from first item, unify with rest
                    let first_ty = self.infer_expr(&items[0])?;
                    for item in items.iter().skip(1) {
                        let item_ty = self.infer_expr(item)?;
                        let _ = self.unify(&first_ty, &item_ty);
                    }
                    Ok(Type::Array(Box::new(self.resolve(&first_ty))))
                }
            }
            Expr::Index { receiver, index } => {
                let recv_ty = self.infer_expr(receiver)?;
                let idx_ty = self.infer_expr(index)?;
                // Index should be Int for arrays
                let _ = self.unify(&idx_ty, &Type::Int);
                // Result type depends on receiver
                match self.resolve(&recv_ty) {
                    Type::Array(elem) => Ok(*elem),
                    Type::Str => Ok(Type::Str), // String indexing returns string/char
                    Type::Dict { value, .. } => Ok(*value),
                    Type::Tuple(_types) => {
                        // Tuple indexing - type depends on index literal
                        // For now, return fresh var since we don't know which element
                        Ok(self.fresh_var())
                    }
                    _ => Ok(self.fresh_var()),
                }
            }
            Expr::If {
                let_pattern,
                condition,
                then_branch,
                else_branch,
            } => {
                let cond_ty = self.infer_expr(condition)?;
                match let_pattern {
                    // `if val n = v: ..` as a value: v is an Optional, n is bound.
                    Some(pattern) => self.bind_pattern(pattern),
                    // Condition should be Bool
                    None => {
                        let _ = self.unify(&cond_ty, &Type::Bool);
                    }
                }
                let then_ty = self.infer_expr(then_branch)?;
                if let Some(else_b) = else_branch {
                    let else_ty = self.infer_expr(else_b)?;
                    // Both branches should have same type
                    let _ = self.unify(&then_ty, &else_ty);
                }
                Ok(self.resolve(&then_ty))
            }
            Expr::Match { subject, arms } => {
                let _ = self.infer_expr(subject)?;
                let result_ty = self.fresh_var();
                self.check_match_arms(arms)?;
                Ok(result_ty)
            }
            Expr::FieldAccess { receiver, field } => {
                let inferred_recv = self.infer_expr(receiver)?;
                let recv_ty = self.resolve(&inferred_recv);
                let recv_ty = self.ownership_receiver(recv_ty, field, false)?;
                match recv_ty {
                    Type::LabeledTuple(fields) => {
                        if let Expr::FieldAccess { field, .. } = expr {
                            if let Some((_, ty)) = fields.iter().find(|(name, _)| name == field) {
                                return Ok(ty.clone());
                            }
                        }
                        Ok(self.fresh_var())
                    }
                    Type::Bitfield(name) => {
                        if self.bitfields.contains_key(&name) {
                            Ok(Type::Int)
                        } else {
                            Ok(self.fresh_var())
                        }
                    }
                    _ => Ok(self.fresh_var()),
                }
            }
            Expr::MethodCall {
                receiver, method, args, ..
            } => {
                let inferred_recv = self.infer_expr(receiver)?;
                for arg in args {
                    let _ = self.infer_expr(&arg.value)?;
                }

                let recv_ty = self.resolve(&inferred_recv);
                let recv_ty = self.ownership_receiver(recv_ty, method, true)?;
                if let Type::Weak(pointee) = &recv_ty {
                    if method == "upgrade" {
                        return Ok(Type::Optional(Box::new(Type::Shared(pointee.clone()))));
                    }
                }
                if let Type::Bitfield(name) = recv_ty {
                    if method == "new" {
                        return Ok(Type::Bitfield(name));
                    }
                }

                // Handle .with for FString literals and tracked variables
                if method == "with" {
                    if let Some(const_keys) = self.get_fstring_keys_from_expr(receiver) {
                        // Validate dict argument against const_keys
                        if let Some(arg) = args.first() {
                            let expected_ty = Type::Dict {
                                key: Box::new(Type::ConstKeySet { keys: const_keys }),
                                value: Box::new(Type::Str),
                            };
                            self.validate_dict_const_keys(&arg.value, &expected_ty)?;
                        }
                        return Ok(Type::Str);
                    }
                }

                Ok(self.fresh_var())
            }
            Expr::StructInit { fields, spread, .. } => {
                for (_, expr) in fields {
                    let _ = self.infer_expr(expr)?;
                }
                if let Some(spread_expr) = spread {
                    let _ = self.infer_expr(spread_expr)?;
                }
                Ok(self.fresh_var())
            }
            Expr::Path(_) => Ok(self.fresh_var()),
            Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    let _ = self.infer_expr(s)?;
                }
                if let Some(e) = end {
                    let _ = self.infer_expr(e)?;
                }
                Ok(self.fresh_var())
            }
            Expr::Dict(entries) => {
                for (k, v) in entries {
                    let _ = self.infer_expr(k)?;
                    let _ = self.infer_expr(v)?;
                }
                Ok(self.fresh_var())
            }
            _ => Ok(self.fresh_var()),
        }
    }
}
