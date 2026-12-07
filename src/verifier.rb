// Rean: Mathematical Soundness Auditor
// Validates theorem consistency, quantifier well-formedness, and proof completeness
// Pure Redblue implementation
//
// This module performs structural checks only. The Lean kernel is the source of
// truth and is invoked by the external verification gate (ops-core/verify.sh).

to _sanitize_text(text)
    if text is nothing then
        give back ""
    end
    if not is_text(text) then
        give back ""
    end
    give back regex_replace(text, "[\\x00-\\x1F\\x7F]", " ")
end

to _is_nonempty_text(value)
    if value is nothing then
        give back no
    end
    if not is_text(value) then
        give back no
    end
    if length(value) is 0 then
        give back no
    end
    give back yes
end

to _is_valid_identifier(name)
    if not _is_nonempty_text(name) then
        give back no
    end
    if length(name) > 128 then
        give back no
    end
    give back regex_is_match(name, "^[A-Za-z0-9_.]+$")
end

to is_valid_kind(kind)
    if kind is "sort" or kind is "var" or kind is "const" then
        give back yes
    end
    if kind is "forall" or kind is "exists" or kind is "lambda" then
        give back yes
    end
    if kind is "implies" or kind is "and" or kind is "or" or kind is "not" then
        give back yes
    end
    if kind is "equals" or kind is "greater_than" or kind is "less_than_or_equal" then
        give back yes
    end
    if kind is "element_of" or kind is "predicate" or kind is "app" then
        give back yes
    end
    if kind is "totient" or kind is "divisors" or kind is "divisor_sum" then
        give back yes
    end
    if kind is "sum_range" or kind is "pow" then
        give back yes
    end
    give back no
end

to validate_ast(node)
    if node is nothing then
        give back { valid: no, error: "Node is null or undefined" }
    end
    if not is_record(node) then
        give back { valid: no, error: "AST node is not a record" }
    end

    set stack to [ { node: node, depth: 0 } ]
    set i to 0
    set node_count to 0
    while i < length(stack)
        set item to stack[i]
        set current to item.node
        set depth to item.depth
        set node_count to node_count + 1
        if node_count > 10000 then
            give back { valid: no, error: "AST exceeds the maximum node count" }
        end
        if depth > 256 then
            give back { valid: no, error: "AST exceeds the maximum depth" }
        end
        if current is nothing then
            give back { valid: no, error: "Malformed AST child node: null" }
        end
        if not is_record(current) then
            give back { valid: no, error: "Malformed AST child node: not a record" }
        end
        set k to current.kind
        if not is_valid_kind(k) then
            give back { valid: no, error: "Unrecognized AST node kind: " + to_text(k) }
        end

        if k is "var" or k is "const" or k is "sort" then
            if not _is_nonempty_text(current.name) then
                give back { valid: no, error: "Malformed " + k + " node: missing name" }
            end
        end

        if k is "forall" or k is "exists" or k is "lambda" then
            if not _is_nonempty_text(current.param) then
                give back { valid: no, error: "Malformed " + k + " node: missing parameter" }
            end
            if not _is_nonempty_text(current.type) then
                give back { valid: no, error: "Malformed " + k + " node: missing type" }
            end
            if current.body is nothing then
                give back { valid: no, error: "Malformed " + k + " node: missing body" }
            end
            set stack to push(stack, { node: current.body, depth: depth + 1 })
        end

        if k is "implies" then
            if current.premise is nothing or current.conclusion is nothing then
                give back { valid: no, error: "Malformed implies node: missing premise or conclusion" }
            end
            set stack to push(stack, { node: current.premise, depth: depth + 1 })
            set stack to push(stack, { node: current.conclusion, depth: depth + 1 })
        end

        if k is "and" or k is "or" or k is "equals" or k is "greater_than" or k is "less_than_or_equal" then
            if current.left is nothing or current.right is nothing then
                give back { valid: no, error: "Malformed " + k + " node: missing left or right operand" }
            end
            set stack to push(stack, { node: current.left, depth: depth + 1 })
            set stack to push(stack, { node: current.right, depth: depth + 1 })
        end

        if k is "not" then
            if current.operand is nothing then
                give back { valid: no, error: "Malformed not node: missing operand" }
            end
            set stack to push(stack, { node: current.operand, depth: depth + 1 })
        end

        if k is "element_of" then
            if current.element is nothing or current.set_expr is nothing then
                give back { valid: no, error: "Malformed element_of node: missing element or set" }
            end
            set stack to push(stack, { node: current.element, depth: depth + 1 })
            set stack to push(stack, { node: current.set_expr, depth: depth + 1 })
        end

        if k is "app" then
            if current.fn is nothing or current.arg is nothing then
                give back { valid: no, error: "Malformed app node: missing fn or arg" }
            end
            set stack to push(stack, { node: current.fn, depth: depth + 1 })
            set stack to push(stack, { node: current.arg, depth: depth + 1 })
        end

        if k is "totient" or k is "divisors" then
            if current.operand is nothing then
                give back { valid: no, error: "Malformed " + k + " node: missing operand" }
            end
            set stack to push(stack, { node: current.operand, depth: depth + 1 })
        end

        if k is "divisor_sum" then
            if not _is_nonempty_text(current.binder) then
                give back { valid: no, error: "Malformed divisor_sum node: missing binder" }
            end
            if current.domain is nothing or current.body is nothing then
                give back { valid: no, error: "Malformed divisor_sum node: missing domain or body" }
            end
            set stack to push(stack, { node: current.domain, depth: depth + 1 })
            set stack to push(stack, { node: current.body, depth: depth + 1 })
        end

        if k is "sum_range" then
            if not _is_nonempty_text(current.binder) then
                give back { valid: no, error: "Malformed sum_range node: missing binder" }
            end
            if current.domain is nothing or current.body is nothing then
                give back { valid: no, error: "Malformed sum_range node: missing domain or body" }
            end
            set stack to push(stack, { node: current.domain, depth: depth + 1 })
            set stack to push(stack, { node: current.body, depth: depth + 1 })
        end

        if k is "pow" then
            if current.base is nothing or current.exponent is nothing then
                give back { valid: no, error: "Malformed pow node: missing base or exponent" }
            end
            set stack to push(stack, { node: current.base, depth: depth + 1 })
            set stack to push(stack, { node: current.exponent, depth: depth + 1 })
        end

        if k is "predicate" then
            if not _is_nonempty_text(current.name) then
                give back { valid: no, error: "Malformed predicate node: missing name" }
            end
            set has_payload to no
            if current.target is not nothing then
                if not is_text(current.target) then
                    give back { valid: no, error: "Malformed predicate node: target must be text" }
                end
                set has_payload to yes
            end
            if current.args is not nothing then
                if not is_list(current.args) then
                    give back { valid: no, error: "Malformed predicate node: args must be a list" }
                end
                if length(current.args) is 0 then
                    give back { valid: no, error: "Malformed predicate node: args is empty" }
                end
                set j to 0
                while j < length(current.args)
                    set arg to current.args[j]
                    if is_record(arg) then
                        set stack to push(stack, { node: arg, depth: depth + 1 })
                    else
                        if not is_text(arg) then
                            give back { valid: no, error: "Malformed predicate node: argument must be text or an AST node" }
                        end
                    end
                    set j to j + 1
                end
                set has_payload to yes
            end
            if current.a is not nothing then
                if not is_text(current.a) or not is_text(current.b) or not is_text(current.c) then
                    give back { valid: no, error: "Malformed predicate node: a, b, and c must all be text" }
                end
                set has_payload to yes
            end
            if has_payload is no then
                give back { valid: no, error: "Malformed predicate node: missing target, args, or a/b/c" }
            end
        end

        set i to i + 1
    end

    give back { valid: yes, error: "" }
end

to audit_theorem(thm)
    if thm is nothing then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem object is empty" }
    end

    if not _is_nonempty_text(thm.name) then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem has no identifier name" }
    end

    if not _is_valid_identifier(thm.name) then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Invalid theorem identifier: only letters, digits, underscore, and dot are allowed" }
    end

    if thm.statement is nothing then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem lacks a formal statement" }
    end

    set ast_check to validate_ast(thm.statement)
    if not ast_check.valid then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem statement AST is invalid: " + ast_check.error }
    end

    if thm.proof_steps is nothing or not is_list(thm.proof_steps) or length(thm.proof_steps) is 0 then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Proof body is empty (unproved conjecture)" }
    end

    set i to 0
    while i < length(thm.proof_steps)
        set step to thm.proof_steps[i]
        if step is nothing or not is_record(step) then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Malformed proof step at position " + to_text(i + 1) }
        end
        if not _is_nonempty_text(step.tactic) then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Proof step " + to_text(i + 1) + " has no tactic" }
        end
        if not _is_nonempty_text(step.explanation) then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Proof step " + to_text(i + 1) + " has no explanation" }
        end
        if length(step.tactic) > 100000 or length(step.explanation) > 100000 then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Proof step " + to_text(i + 1) + " exceeds the maximum size" }
        end
        set safe_tactic to _sanitize_text(step.tactic)
        if contains(safe_tactic, "sorry") or contains(safe_tactic, "admit") then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Proof contains an unproven placeholder (sorry/admit)" }
        end
        set i to i + 1
    end

    give back {
        sound: yes,
        kernel_verified: no,
        verification: "structural",
        reason: "Theorem '" + _sanitize_text(thm.name) + "' passed Rean structural soundness checks (valid statement AST, proof steps present, no sorry/admit). Lean kernel verification is performed by the external verification gate."
    }
end

to serialize_ast(node)
    give back json.stringify(node)
end

to deserialize_ast(text)
    if text is nothing then
        give back { kind: "error", ok: no, error: "Cannot deserialize empty JSON input" }
    end
    if not is_text(text) then
        give back { kind: "error", ok: no, error: "JSON input must be text" }
    end
    if length(text) > 1048576 then
        give back { kind: "error", ok: no, error: "JSON input exceeds the maximum size of 1 MiB" }
    end
    set out to { kind: "error", ok: no, error: "Invalid JSON input" }
    try
        set parsed to json.parse(text)
        set out to parsed
    catch err
        set out to { kind: "error", ok: no, error: "Invalid JSON input: " + _sanitize_text(to_text(err)) }
    end
    give back out
end

to roundtrip_ast(node)
    set out to { kind: "error", ok: no, error: "AST round-trip failed" }
    try
        set before_text to json.stringify(node)
        if length(before_text) > 1048576 then
            give back { kind: "error", ok: no, error: "Serialized AST exceeds the maximum size of 1 MiB" }
        end
        set out to json.parse(before_text)
    catch err
        set out to { kind: "error", ok: no, error: "AST round-trip failed: " + _sanitize_text(to_text(err)) }
    end
    give back out
end

to roundtrip(node)
    give back roundtrip_ast(node)
end

to verify_roundtrip(node)
    if node is nothing then
        give back { ok: no, reason: "Cannot round-trip an empty AST node." }
    end

    set ast_check to validate_ast(node)
    if not ast_check.valid then
        give back { ok: no, reason: "AST failed validation before round-trip: " + ast_check.error }
    end

    set before_text to ""
    set restored to nothing
    try
        set before_text to json.stringify(node)
        if length(before_text) > 1048576 then
            give back { ok: no, reason: "Serialized AST exceeds the maximum size of 1 MiB." }
        end
        set restored to json.parse(before_text)
    catch err
        give back { ok: no, reason: "AST round-trip failed: " + _sanitize_text(to_text(err)) }
    end

    set restored_check to validate_ast(restored)
    if not restored_check.valid then
        give back { ok: no, reason: "Round-tripped AST failed validation: " + restored_check.error, ast: restored, text: before_text }
    end

    set after_text to json.stringify(restored)

    if before_text is after_text then
        give back { ok: yes, reason: "AST round-trip preserved the complete node structure.", ast: restored, text: before_text }
    end

    give back { ok: no, reason: "AST round-trip altered the serialized node structure.", ast: restored, text: before_text }
end
