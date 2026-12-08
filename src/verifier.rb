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
    set out to regex_replace(text, "[\\x00-\\x1F\\x7F-\\x9F\\u00A0\\u00AD\\u1680\\u2000-\\u200F\\u2028-\\u202F\\u205F\\u2060-\\u206F\\u3000\\uFEFF]", " ")
    give back regex_replace(out, "\\p" + "{" + "Cf" + "}", " ")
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

to _text_size(value)
    if not is_text(value) then
        give back 0
    end
    give back length(value)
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

to _is_safe_finset_domain(domain)
    if domain is nothing or not is_record(domain) then
        give back no
    end
    if domain.kind is "var" then
        if not _is_valid_identifier(domain.name) then
            give back no
        end
        give back yes
    end
    if domain.kind is "const" then
        if not is_text(domain.name) then
            give back no
        end
        if domain.name is "{}" then
            give back yes
        end
        if regex_is_match(domain.name, "^\\{[0-9]+(, [0-9]+)*\\}$") then
            give back yes
        end
        if regex_is_match(domain.name, "^\\[[0-9]+(, [0-9]+)*\\]$") then
            give back yes
        end
        if regex_is_match(domain.name, "^range [A-Za-z0-9_.]+$") then
            give back yes
        end
    end
    give back no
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
    if kind is "equals" or kind is "sub" or kind is "greater_than" or kind is "less_than_or_equal" or kind is "mul" then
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
    if kind is "finset_sum" or kind is "padic_val" or kind is "floor_div" then
        give back yes
    end
    if kind is "factorial_val" then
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
    set text_total to 0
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

        set text_total to text_total + _text_size(current.name) + _text_size(current.param) + _text_size(current.type) + _text_size(current.binder) + _text_size(current.target) + _text_size(current.a) + _text_size(current.b) + _text_size(current.c)
        if text_total > 1048576 then
            give back { valid: no, error: "AST exceeds the maximum text budget of 1 MiB" }
        end

        if k is "var" or k is "const" or k is "sort" then
            if not _is_nonempty_text(current.name) then
                give back { valid: no, error: "Malformed " + k + " node: missing name" }
            end
            if length(current.name) > 4096 then
                give back { valid: no, error: "Malformed " + k + " node: name exceeds the maximum length" }
            end
        end

        if k is "forall" or k is "exists" or k is "lambda" then
            if not _is_nonempty_text(current.param) then
                give back { valid: no, error: "Malformed " + k + " node: missing parameter" }
            end
            if not _is_nonempty_text(current.type) then
                give back { valid: no, error: "Malformed " + k + " node: missing type" }
            end
            if length(current.param) > 4096 or length(current.type) > 4096 then
                give back { valid: no, error: "Malformed " + k + " node: parameter or type exceeds the maximum length" }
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

        if k is "and" or k is "or" or k is "equals" or k is "sub" or k is "greater_than" or k is "less_than_or_equal" or k is "mul" then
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
            if length(current.binder) > 4096 then
                give back { valid: no, error: "Malformed divisor_sum node: binder exceeds the maximum length" }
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
            if length(current.binder) > 4096 then
                give back { valid: no, error: "Malformed sum_range node: binder exceeds the maximum length" }
            end
            if current.domain is nothing or current.body is nothing then
                give back { valid: no, error: "Malformed sum_range node: missing domain or body" }
            end
            if not _is_safe_finset_domain(current.domain) then
                give back { valid: no, error: "Malformed sum_range node: domain must be a variable or a finite numeric set" }
            end
            set stack to push(stack, { node: current.domain, depth: depth + 1 })
            set stack to push(stack, { node: current.body, depth: depth + 1 })
        end

        if k is "finset_sum" then
            if not _is_nonempty_text(current.binder) then
                give back { valid: no, error: "Malformed finset_sum node: missing binder" }
            end
            if length(current.binder) > 4096 then
                give back { valid: no, error: "Malformed finset_sum node: binder exceeds the maximum length" }
            end
            if current.domain is nothing or current.body is nothing then
                give back { valid: no, error: "Malformed finset_sum node: missing domain or body" }
            end
            if not _is_safe_finset_domain(current.domain) then
                give back { valid: no, error: "Malformed finset_sum node: domain must be a variable or a finite numeric set" }
            end
            set stack to push(stack, { node: current.domain, depth: depth + 1 })
            set stack to push(stack, { node: current.body, depth: depth + 1 })
        end

        if k is "padic_val" then
            if current.base is nothing or current.operand is nothing then
                give back { valid: no, error: "Malformed padic_val node: missing base or operand" }
            end
            set stack to push(stack, { node: current.base, depth: depth + 1 })
            set stack to push(stack, { node: current.operand, depth: depth + 1 })
        end

        if k is "factorial_val" then
            if current.base is nothing or current.operand is nothing then
                give back { valid: no, error: "Malformed factorial_val node: missing base or operand" }
            end
            set stack to push(stack, { node: current.base, depth: depth + 1 })
            set stack to push(stack, { node: current.operand, depth: depth + 1 })
        end

        if k is "floor_div" then
            if current.numerator is nothing or current.denominator is nothing then
                give back { valid: no, error: "Malformed floor_div node: missing numerator or denominator" }
            end
            set stack to push(stack, { node: current.numerator, depth: depth + 1 })
            set stack to push(stack, { node: current.denominator, depth: depth + 1 })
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
            if length(current.name) > 4096 then
                give back { valid: no, error: "Malformed predicate node: name exceeds the maximum length" }
            end
            if current.name is "Gcd" or current.name is "Nat.gcd" or current.name is "Dvd" or current.name is "Nat.dvd" then
                if current.args is nothing then
                    give back { valid: no, error: "Malformed predicate node: " + current.name + " requires exactly 2 arguments" }
                end
                if not is_list(current.args) then
                    give back { valid: no, error: "Malformed predicate node: args must be a list" }
                end
                if not (length(current.args) is 2) then
                    give back { valid: no, error: "Malformed predicate node: " + current.name + " requires exactly 2 arguments" }
                end
            end
            set has_payload to no
            if current.target is not nothing then
                if not is_text(current.target) then
                    give back { valid: no, error: "Malformed predicate node: target must be text" }
                end
                if length(current.target) > 4096 then
                    give back { valid: no, error: "Malformed predicate node: target exceeds the maximum length" }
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
                if length(current.args) > 10000 then
                    give back { valid: no, error: "AST exceeds the maximum node count" }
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
                        if length(arg) > 4096 then
                            give back { valid: no, error: "Malformed predicate node: argument exceeds the maximum length" }
                        end
                        set node_count to node_count + 1
                        if node_count > 10000 then
                            give back { valid: no, error: "AST exceeds the maximum node count" }
                        end
                        set text_total to text_total + length(arg)
                        if text_total > 1048576 then
                            give back { valid: no, error: "AST exceeds the maximum text budget of 1 MiB" }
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
                if length(current.a) > 4096 or length(current.b) > 4096 or length(current.c) > 4096 then
                    give back { valid: no, error: "Malformed predicate node: a, b, or c exceeds the maximum length" }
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

to _extract_param_name(entry)
    give back regex_replace(_sanitize_text(entry), " :.*$", "")
end

to _is_valid_param_entry(entry)
    if not _is_nonempty_text(entry) then
        give back no
    end
    if length(entry) > 512 then
        give back no
    end
    give back regex_is_match(entry, "^[A-Za-z0-9_.]+( :.+)?$")
end

to _contains_forbidden_tactic(tactic)
    if not is_text(tactic) then
        give back no
    end
    give back regex_is_match(tactic, "(?i)\\b(sorry|admit|sorryax|native_decide|ofreducebool|implemented_by|axiom|constant|opaque|unsafe|extern)\\b")
end

to audit_theorem(thm)
    if thm is nothing then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem object is empty" }
    end

    if not is_record(thm) then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem object is not a record" }
    end

    if not _is_nonempty_text(thm.name) then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem has no identifier name" }
    end

    if not _is_valid_identifier(thm.name) then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Invalid theorem identifier: only letters, digits, underscore, and dot are allowed" }
    end

    set declared_params to thm.params
    if declared_params is nothing then
        set declared_params to []
    end
    if not is_list(declared_params) then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem parameters must be a list" }
    end
    if length(declared_params) > 256 then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem declaration exceeds the maximum parameter count" }
    end
    set param_names to []
    set pindex to 0
    while pindex < length(declared_params)
        set param_entry to declared_params[pindex]
        if not _is_valid_param_entry(param_entry) then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Malformed theorem parameter at position " + to_text(pindex + 1) }
        end
        set param_name to _extract_param_name(param_entry)
        if not _is_valid_identifier(param_name) then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Invalid theorem parameter identifier at position " + to_text(pindex + 1) }
        end
        set param_names to push(param_names, param_name)
        set pindex to pindex + 1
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

    if length(thm.proof_steps) > 2048 then
        give back { sound: no, kernel_verified: no, verification: "structural", reason: "Proof body exceeds the maximum step count" }
    end

    set i to 0
    set step_text_total to 0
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
        set step_text_total to step_text_total + length(step.tactic) + length(step.explanation)
        if step_text_total > 1048576 then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Proof body exceeds the maximum text budget of 1 MiB" }
        end
        set safe_tactic to _sanitize_text(step.tactic)
        if _contains_forbidden_tactic(safe_tactic) then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Proof contains a forbidden trust escape (sorry/admit/native_decide/axiom/unsafe/etc.)" }
        end
        set i to i + 1
    end

    set binder to thm.statement
    set binder_depth to 0
    while binder is not nothing and is_record(binder) and binder.kind is "forall" and binder_depth < 256
        set binder_name to _sanitize_text(binder.param)
        if not contains(param_names, binder_name) then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem statement binder '" + binder_name + "' is not declared in the theorem parameters" }
        end
        set binder to binder.body
        set binder_depth to binder_depth + 1
    end

    give back {
        sound: yes,
        kernel_verified: no,
        verification: "structural",
        reason: "Theorem '" + _sanitize_text(thm.name) + "' passed Rean structural soundness checks (valid statement AST, proof steps present, no sorry/admit or unsafe trust escapes). Lean kernel verification is performed by the external verification gate."
    }
end

to _serialize_ast_checked(node)
    set ast_check to validate_ast(node)
    if not ast_check.valid then
        give back { ok: no, error: ast_check.error, text: "" }
    end
    set text to ""
    try
        set text to json.stringify(node)
    catch err
        give back { ok: no, error: "AST serialization failed: " + _sanitize_text(to_text(err)), text: "" }
    end
    if length(text) > 1048576 then
        give back { ok: no, error: "Serialized AST exceeds the maximum size of 1 MiB", text: "" }
    end
    give back { ok: yes, error: "", text: text }
end

to serialize_ast(node)
    set guarded to _serialize_ast_checked(node)
    if guarded.ok then
        give back guarded.text
    end
    give back json.stringify({ kind: "error", ok: no, error: guarded.error })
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
        if parsed is nothing then
            set out to { kind: "error", ok: no, error: "JSON input is not an AST node: found null" }
        else
            if not is_record(parsed) then
                set out to { kind: "error", ok: no, error: "JSON input is not an AST node: expected a record" }
            else
                if not _is_nonempty_text(parsed.kind) then
                    set out to { kind: "error", ok: no, error: "JSON input is not an AST node: missing kind" }
                else
                    set ast_check to validate_ast(parsed)
                    if not ast_check.valid then
                        set out to { kind: "error", ok: no, error: "JSON input is not a valid AST: " + ast_check.error }
                    else
                        set out to parsed
                    end
                end
            end
        end
    catch err
        set out to { kind: "error", ok: no, error: "Invalid JSON input: " + _sanitize_text(to_text(err)) }
    end
    give back out
end

to roundtrip_ast(node)
    set guarded to _serialize_ast_checked(node)
    if not guarded.ok then
        give back { kind: "error", ok: no, error: guarded.error }
    end
    set out to { kind: "error", ok: no, error: "AST round-trip failed" }
    try
        set parsed to json.parse(guarded.text)
        if parsed is nothing then
            set out to { kind: "error", ok: no, error: "AST round-trip produced a null value" }
        else
            if not is_record(parsed) then
                set out to { kind: "error", ok: no, error: "AST round-trip produced a non-record value" }
            else
                set restored_check to validate_ast(parsed)
                if not restored_check.valid then
                    set out to { kind: "error", ok: no, error: "Round-tripped AST failed validation: " + restored_check.error }
                else
                    set out to parsed
                end
            end
        end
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

    set guarded to _serialize_ast_checked(node)
    if not guarded.ok then
        give back { ok: no, reason: "AST failed validation before round-trip: " + guarded.error }
    end

    set before_text to guarded.text
    set restored to nothing
    try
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
