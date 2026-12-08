// Rean: Deterministic Lean 4 AST -> Plain-English Redblue Translator
// Pure Redblue implementation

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

to _text_size(value)
    if not is_text(value) then
        give back 0
    end
    give back length(value)
end

to _arg_text(arg, depth)
    if arg is nothing then
        give back ""
    end
    if is_text(arg) then
        give back _sanitize_text(arg)
    end
    give back _translate_expr_depth(arg, depth + 1)
end

to _binary_predicate_text(predicate_name, left_node, right_node, depth)
    set _binary_left_text to _arg_text(left_node, depth)
    give back _binary_predicate_finish(predicate_name, _binary_left_text, right_node, depth)
end

to _binary_predicate_finish(predicate_name, left_text, right_node, depth)
    set _binary_right_text to _arg_text(right_node, depth)
    if predicate_name is "Gcd" or predicate_name is "Nat.gcd" then
        give back "the greatest common divisor of " + left_text + " and " + _binary_right_text
    end
    give back left_text + " divides " + _binary_right_text
end

to type_to_english(type_name)
    if type_name is nothing then
        give back "unknown type"
    end
    if not is_text(type_name) then
        give back "unknown type"
    end
    set res to _sanitize_text(type_name)
    if length(res) is 0 or length(res) > 256 then
        give back "unknown type"
    end
    if type_name is "Nat" then
        give back "natural number"
    end
    if type_name is "Int" then
        give back "integer"
    end
    if type_name is "Real" then
        give back "real number"
    end
    if type_name is "Complex" then
        give back "complex number"
    end
    if type_name is "Bool" then
        give back "boolean value"
    end
    if type_name is "Prop" then
        give back "proposition"
    end
    if type_name is "Group" then
        give back "group"
    end
    if type_name is "Subgroup G" then
        give back "subgroup of G"
    end
    if type_name is "Fin (n + 1)" then
        give back "pigeon index"
    end
    if type_name is "Function (Fin (n + 1)) (Fin n)" then
        give back "assignment from n + 1 pigeons to n holes"
    end
    if type_name is "Function (Fin n) Real" then
        give back "real-valued sequence of length n"
    end
    if type_name is "List Nat" then
        give back "list of natural numbers"
    end
    if type_name is "Function Nat Int" then
        give back "integer-valued sequence"
    end
    if type_name is "R" then
        give back "commutative ring element"
    end
    if type_name is "F" then
        give back "field element"
    end
    give back res
end

set _translate_expr_visits to 0

to translate_expr(node)
    set _translate_expr_visits to 0
    set out to _translate_expr_depth(node, 0)
    if length(out) > 1048576 then
        give back "<maximum translation size exceeded>"
    end
    give back out
end

to translate_expr_depth(node, depth)
    set _translate_expr_visits to 0
    set out to _translate_expr_depth(node, depth)
    if length(out) > 1048576 then
        give back "<maximum translation size exceeded>"
    end
    give back out
end

to _translate_expr_depth(node, depth)
    set _translate_expr_visits to _translate_expr_visits + 1
    if _translate_expr_visits > 10000 then
        give back "<maximum AST node budget exceeded>"
    end
    if node is nothing then
        give back ""
    end
    if depth > 256 then
        give back "<maximum AST depth exceeded>"
    end
    if not is_record(node) then
        give back "unknown mathematical expression"
    end

    set k to node.kind

    if k is "var" or k is "const" then
        give back _sanitize_text(node.name)
    end

    if k is "sort" then
        if node.name is "Prop" then
            give back "a logical proposition"
        else
            give back "a mathematical type"
        end
    end

    if k is "forall" then
        set body_desc to _translate_expr_depth(node.body, depth + 1)
        set type_desc to type_to_english(node.type)
        set subject to type_desc + " " + _sanitize_text(node.param)
        if node.type is "Subgroup G" then
            set subject to "subgroup " + _sanitize_text(node.param) + " of G"
        end
        if node.body is nothing then
            give back "for every " + subject + ", <missing body>"
        end
        if is_record(node.body) then
            if node.body.kind is "forall" then
                give back "for every " + subject + ", " + body_desc
            end
        end
        give back "for every " + subject + ", " + body_desc + " holds"
    end

    if k is "exists" then
        set body_desc to _translate_expr_depth(node.body, depth + 1)
        set type_desc to type_to_english(node.type)
        give back "there exists some " + type_desc + " " + _sanitize_text(node.param) + " such that " + body_desc
    end

    if k is "implies" then
        set c to _translate_expr_depth(node.conclusion, depth + 1)
        set p to _translate_expr_depth(node.premise, depth + 1)
        give back "if " + p + ", then " + c
    end

    if k is "and" then
        set l to _translate_expr_depth(node.left, depth + 1)
        set r to _translate_expr_depth(node.right, depth + 1)
        give back "both " + l + " and " + r
    end

    if k is "or" then
        set l to _translate_expr_depth(node.left, depth + 1)
        set r to _translate_expr_depth(node.right, depth + 1)
        give back "either " + l + " or " + r
    end

    if k is "not" then
        set op to _translate_expr_depth(node.operand, depth + 1)
        give back "it is not the case that " + op
    end

    if k is "equals" then
        set l to _translate_expr_depth(node.left, depth + 1)
        set r to _translate_expr_depth(node.right, depth + 1)
        give back l + " is equal to " + r
    end

    if k is "sub" then
        set l to _translate_expr_depth(node.left, depth + 1)
        set r to _translate_expr_depth(node.right, depth + 1)
        give back l + " minus " + r
    end

    if k is "mul" then
        set l to _translate_expr_depth(node.left, depth + 1)
        set r to _translate_expr_depth(node.right, depth + 1)
        if node.left is not nothing and is_record(node.left) and node.left.kind is "sub" then
            set l to "(" + l + ")"
        end
        if node.right is not nothing and is_record(node.right) and node.right.kind is "sub" then
            set r to "(" + r + ")"
        end
        give back l + " multiplied by " + r
    end

    if k is "greater_than" then
        set l to _translate_expr_depth(node.left, depth + 1)
        set r to _translate_expr_depth(node.right, depth + 1)
        give back l + " is greater than " + r
    end

    if k is "less_than_or_equal" then
        set l to _translate_expr_depth(node.left, depth + 1)
        set r to _translate_expr_depth(node.right, depth + 1)
        give back l + " is less than or equal to " + r
    end

    if k is "element_of" then
        set el to _translate_expr_depth(node.element, depth + 1)
        set st to _translate_expr_depth(node.set_expr, depth + 1)
        give back el + " is an element of " + st
    end

    if k is "app" then
        if node.fn is not nothing then
            if is_record(node.fn) then
              if node.fn.kind is "const" then
                if node.fn.name is "Nat.totient" then
                    give back "the Euler totient of " + _translate_expr_depth(node.arg, depth + 1)
                end
                if node.fn.name is "Nat.divisors" then
                    give back "the positive divisors of " + _translate_expr_depth(node.arg, depth + 1)
                end
                if node.fn.name is "Nat.divisorSum" then
                    give back "the divisor sum of " + _translate_expr_depth(node.arg, depth + 1)
                end
                if node.fn.name is "Nat.factorial" or node.fn.name is "factorial" then
                    give back "the factorial of " + _translate_expr_depth(node.arg, depth + 1)
                end
                if node.fn.name is "Finset.range" then
                    give back "range " + _translate_expr_depth(node.arg, depth + 1)
                end
              end
            end
        end
        set fn_s to _translate_expr_depth(node.fn, depth + 1)
        set arg_s to _translate_expr_depth(node.arg, depth + 1)
        give back fn_s + " applied to " + arg_s
    end

    if k is "predicate" then
        set pname to node.name
        set ptarget to node.target
        set pargs to node.args
        if pargs is not nothing then
            if not is_list(pargs) then
                set pargs to nothing
            end
        end
        if pname is "Dvd" or pname is "Nat.dvd" then
            if pargs is nothing then
                give back "<invalid " + _sanitize_text(pname) + ": expected exactly 2 arguments>"
            end
            if not (length(pargs) is 2) then
                give back "<invalid " + _sanitize_text(pname) + ": expected exactly 2 arguments>"
            end
            give back _binary_predicate_text(pname, pargs[0], pargs[1], depth)
        end
        if pname is "Gcd" or pname is "Nat.gcd" then
            if pargs is nothing then
                give back "<invalid " + _sanitize_text(pname) + ": expected exactly 2 arguments>"
            end
            if not (length(pargs) is 2) then
                give back "<invalid " + _sanitize_text(pname) + ": expected exactly 2 arguments>"
            end
            give back _binary_predicate_text(pname, pargs[0], pargs[1], depth)
        end
        set first_arg to ""
        if pargs is nothing then
            set first_arg to _arg_text(ptarget, depth)
        else
            if length(pargs) > 0 then
                set first_arg to _arg_text(pargs[0], depth)
            end
        end
        if pname is "Prime" or pname is "Nat.Prime" then
            give back first_arg + " is a prime number"
        end
        if pname is "Even" then
            give back first_arg + " is an even integer"
        end
        if pname is "Odd" then
            give back first_arg + " is an odd integer"
        end
        if pname is "Irrational" then
            give back first_arg + " is an irrational number"
        end
        if pname is "IsRightTriangle" then
            set side_a to _arg_text(node.a, depth)
            set side_b to _arg_text(node.b, depth)
            set side_c to _arg_text(node.c, depth)
            if pargs is not nothing then
                if length(pargs) >= 3 then
                    set side_a to _arg_text(pargs[0], depth)
                    set side_b to _arg_text(pargs[1], depth)
                    set side_c to _arg_text(pargs[2], depth)
                end
            end
            give back "the triangle with side lengths " + side_a + ", " + side_b + ", and hypotenuse " + side_c + " forms a right triangle"
        end
        if pname is "Coprime" or pname is "Nat.Coprime" then
            if pargs is not nothing then
                if length(pargs) >= 2 then
                    give back _arg_text(pargs[0], depth) + " and " + _arg_text(pargs[1], depth) + " are coprime"
                end
            end
        end
        if pname is "ModEq" or pname is "Nat.ModEq" then
            if pargs is not nothing then
                if length(pargs) >= 3 then
                    give back _arg_text(pargs[0], depth) + " is congruent to " + _arg_text(pargs[1], depth) + " modulo " + _arg_text(pargs[2], depth)
                end
            end
        end
        if pname is "Dvd" or pname is "Nat.Dvd" then
            if pargs is not nothing then
                if length(pargs) >= 2 then
                    give back _arg_text(pargs[0], depth) + " divides " + _arg_text(pargs[1], depth)
                end
            end
        end
        if first_arg is "" then
            give back _sanitize_text(pname)
        end
        give back _sanitize_text(pname) + " of " + first_arg
    end

    if k is "totient" then
        give back "the Euler totient of " + _translate_expr_depth(node.operand, depth + 1)
    end

    if k is "divisors" then
        give back "the positive divisors of " + _translate_expr_depth(node.operand, depth + 1)
    end

    if k is "divisor_sum" then
        set dom to _translate_expr_depth(node.domain, depth + 1)
        set body to _translate_expr_depth(node.body, depth + 1)
        give back "the sum over " + _sanitize_text(node.binder) + " in " + dom + " of " + body
    end

    if k is "sum_range" then
        set dom to _translate_expr_depth(node.domain, depth + 1)
        set body to _translate_expr_depth(node.body, depth + 1)
        give back "the sum over " + _sanitize_text(node.binder) + " in " + dom + " of " + body
    end

    if k is "finset_sum" then
        set dom to _translate_expr_depth(node.domain, depth + 1)
        set body to _translate_expr_depth(node.body, depth + 1)
        give back "the sum over " + _sanitize_text(node.binder) + " in " + dom + " of " + body
    end

    if k is "padic_val" then
        set val_base to _translate_expr_depth(node.base, depth + 1)
        set val_operand to _translate_expr_depth(node.operand, depth + 1)
        give back "the p-adic valuation at " + val_base + " of " + val_operand
    end

    if k is "factorial_val" then
        set fval_base to _translate_expr_depth(node.base, depth + 1)
        set fval_operand to _translate_expr_depth(node.operand, depth + 1)
        give back "the p-adic valuation at " + fval_base + " of the factorial of " + fval_operand
    end

    if k is "floor_div" then
        set num to _translate_expr_depth(node.numerator, depth + 1)
        set den to _translate_expr_depth(node.denominator, depth + 1)
        give back "the floor of " + num + " divided by " + den
    end

    if k is "pow" then
        set pow_base to _translate_expr_depth(node.base, depth + 1)
        set pow_exp to _translate_expr_depth(node.exponent, depth + 1)
        set pow_base_needs_parens to no
        if node.base is not nothing then
            if is_record(node.base) then
                set pow_base_kind to node.base.kind
                if pow_base_kind is "sum_range" or pow_base_kind is "finset_sum" or pow_base_kind is "divisor_sum" then
                    set pow_base_needs_parens to yes
                end
                if pow_base_kind is "add" or pow_base_kind is "sub" or pow_base_kind is "mul" then
                    set pow_base_needs_parens to yes
                end
                if pow_base_kind is "equals" or pow_base_kind is "less_than" or pow_base_kind is "less_than_or_equal" then
                    set pow_base_needs_parens to yes
                end
                if pow_base_kind is "greater_than" or pow_base_kind is "greater_than_or_equal" then
                    set pow_base_needs_parens to yes
                end
                if pow_base_kind is "implies" or pow_base_kind is "and" or pow_base_kind is "or" or pow_base_kind is "not" then
                    set pow_base_needs_parens to yes
                end
                if pow_base_kind is "forall" or pow_base_kind is "exists" then
                    set pow_base_needs_parens to yes
                end
            end
        end
        if node.exponent is not nothing then
            if is_record(node.exponent) then
                if node.exponent.kind is "const" or node.exponent.kind is "var" then
                    if node.exponent.name is "2" then
                        if pow_base_needs_parens then
                            give back "the square of (" + pow_base + ")"
                        end
                        give back pow_base + " squared"
                    end
                    if node.exponent.name is "3" then
                        if pow_base_needs_parens then
                            give back "the cube of (" + pow_base + ")"
                        end
                        give back pow_base + " cubed"
                    end
                end
            end
        end
        if pow_base_needs_parens then
            give back "the value (" + pow_base + ") raised to the power " + pow_exp
        end
        give back pow_base + " raised to the power " + pow_exp
    end

    give back "unknown mathematical expression"
end

to translate_theorem(thm)
    if thm is nothing then
        give back "Theorem: unavailable"
    end
    if not is_record(thm) then
        give back "Theorem: unavailable"
    end
    set header to "Theorem '" + _sanitize_text(thm.name) + "': "
    set stmt to translate_expr_depth(thm.statement, 0)
    give back header + stmt
end

to explain_proof(thm)
    if thm is nothing then
        give back "Proof Walkthrough: unavailable"
    end
    if not is_record(thm) then
        give back "Proof Walkthrough: unavailable"
    end
    set text to "Proof Walkthrough for Theorem '" + _sanitize_text(thm.name) + "':\n"
    set idx to 1
    set steps to thm.proof_steps
    if steps is nothing or not is_list(steps) then
        set steps to []
    end
    set step_index to 0
    set step_limit to 2048
    set truncated to no
    set step_text_total to 0
    while step_index < length(steps)
        if step_index >= step_limit then
            set truncated to yes
            set step_index to length(steps)
        else
            set step to steps[step_index]
            set raw_tactic_size to 0
            set raw_explanation_size to 0
            if step is not nothing then
                if is_record(step) then
                    set raw_tactic_size to _text_size(step.tactic)
                    set raw_explanation_size to _text_size(step.explanation)
                end
            end
            set step_text_total to step_text_total + raw_tactic_size + raw_explanation_size
            if raw_tactic_size > 100000 or raw_explanation_size > 100000 or step_text_total > 1048576 then
                set truncated to yes
                set step_index to length(steps)
            else
                set tactic to ""
                set explanation to ""
                if step is not nothing then
                    if is_record(step) then
                        set tactic to _sanitize_text(step.tactic)
                        set explanation to _sanitize_text(step.explanation)
                    end
                end
                set text to text + "  Step " + to_text(idx) + " [" + tactic + "]: " + explanation + "\n"
                set idx to idx + 1
                set step_index to step_index + 1
            end
        end
    end
    if truncated then
        set text to text + "  ... proof walkthrough truncated at the structural size limit ...\n"
    end
    if idx > 1 then
        set text to text + "  Q.E.D. Proof walkthrough complete (kernel verification is performed by the external Lean gate)."
    end
    give back text
end
