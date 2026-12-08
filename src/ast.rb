// Rean: Lean 4 AST Node Definitions & Constructors
// Pure Redblue implementation

to make_sort(name)
    give back { kind: "sort", name: name }
end

to make_var(name)
    give back { kind: "var", name: name }
end

to make_const(name)
    give back { kind: "const", name: name }
end

to make_app(fn_expr, arg_expr)
    give back { kind: "app", fn: fn_expr, arg: arg_expr }
end

to make_lambda(param, type_expr, body)
    give back { kind: "lambda", param: param, type: type_expr, body: body }
end

to make_forall(param, type_name, body)
    give back { kind: "forall", param: param, type: type_name, body: body }
end

to make_exists(param, type_name, body)
    give back { kind: "exists", param: param, type: type_name, body: body }
end

to make_implies(premise, conclusion)
    give back { kind: "implies", premise: premise, conclusion: conclusion }
end

to make_and(left, right)
    give back { kind: "and", left: left, right: right }
end

to make_or(left, right)
    give back { kind: "or", left: left, right: right }
end

to make_not(operand)
    give back { kind: "not", operand: operand }
end

to make_equals(left, right)
    give back { kind: "equals", left: left, right: right }
end

to make_sub(left, right)
    give back { kind: "sub", left: left, right: right }
end

to make_greater_than(left, right)
    give back { kind: "greater_than", left: left, right: right }
end

to make_less_than_or_equal(left, right)
    give back { kind: "less_than_or_equal", left: left, right: right }
end

to make_element_of(elem, set_expr)
    give back { kind: "element_of", element: elem, set_expr: set_expr }
end

to make_predicate(name, args)
    give back { kind: "predicate", name: name, args: args }
end

to make_sum_range(binder, domain, body)
    give back { kind: "sum_range", binder: binder, domain: domain, body: body }
end

to make_divisor_sum(binder, domain, body)
    give back { kind: "divisor_sum", binder: binder, domain: domain, body: body }
end

to make_finset_sum(binder, domain, body)
    give back { kind: "finset_sum", binder: binder, domain: domain, body: body }
end

to make_padic_val(base, operand)
    give back { kind: "padic_val", base: base, operand: operand }
end

to make_floor_div(numerator, denominator)
    give back { kind: "floor_div", numerator: numerator, denominator: denominator }
end

to make_factorial_val(base, operand)
    give back { kind: "factorial_val", base: base, operand: operand }
end

to make_pow(base, exponent)
    give back { kind: "pow", base: base, exponent: exponent }
end

to make_theorem(name, params, statement, proof_steps)
    give back {
        kind: "theorem",
        name: name,
        params: params,
        statement: statement,
        proof_steps: proof_steps
    }
end

to make_tactic_step(tactic, explanation)
    give back {
        kind: "tactic_step",
        tactic: tactic,
        explanation: explanation
    }
end
