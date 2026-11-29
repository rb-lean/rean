// Rean: Lean 4 AST Node Definitions & Constructors
// Pure Redblue implementation

define make_sort(name)
    return { kind: "sort", name: name }
end

define make_var(name)
    return { kind: "var", name: name }
end

define make_const(name)
    return { kind: "const", name: name }
end

define make_app(fn_expr, arg_expr)
    return { kind: "app", fn: fn_expr, arg: arg_expr }
end

define make_lambda(param, type_expr, body)
    return { kind: "lambda", param: param, type: type_expr, body: body }
end

define make_forall(param, type_name, body)
    return { kind: "forall", param: param, type: type_name, body: body }
end

define make_exists(param, type_name, body)
    return { kind: "exists", param: param, type: type_name, body: body }
end

define make_implies(premise, conclusion)
    return { kind: "implies", premise: premise, conclusion: conclusion }
end

define make_and(left, right)
    return { kind: "and", left: left, right: right }
end

define make_or(left, right)
    return { kind: "or", left: left, right: right }
end

define make_not(operand)
    return { kind: "not", operand: operand }
end

define make_equals(left, right)
    return { kind: "equals", left: left, right: right }
end

define make_greater_than(left, right)
    return { kind: "greater_than", left: left, right: right }
end

define make_less_than_or_equal(left, right)
    return { kind: "less_than_or_equal", left: left, right: right }
end

define make_element_of(elem, set_expr)
    return { kind: "element_of", element: elem, set: set_expr }
end

define make_predicate(name, args)
    return { kind: "predicate", name: name, args: args }
end

define make_theorem(name, params, statement, proof_steps)
    return {
        kind: "theorem",
        name: name,
        params: params,
        statement: statement,
        proof_steps: proof_steps
    }
end

define make_tactic_step(tactic, explanation)
    return {
        kind: "tactic_step",
        tactic: tactic,
        explanation: explanation
    }
end
