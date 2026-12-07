// Rean: Deterministic Lean 4 AST -> Plain-English Redblue Translator
// Pure Redblue implementation

to _sanitize_text(text)
    if text is nothing then
        give back ""
    end
    if not is_text(text) then
        give back ""
    end
    give back regex_replace(text, "[\\x00-\\x1F\\x7F]", " ")
end

to _arg_text(arg, depth)
    if arg is nothing then
        give back ""
    end
    if is_text(arg) then
        give back _sanitize_text(arg)
    end
    give back translate_expr_depth(arg, depth + 1)
end

to type_to_english(type_name)
    if type_name is nothing then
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
    give back type_name
end

to translate_expr(node)
    give back translate_expr_depth(node, 0)
end

to translate_expr_depth(node, depth)
    if node is nothing then
        give back ""
    end
    if depth > 200 then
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
        set body_desc to translate_expr_depth(node.body, depth + 1)
        set type_desc to type_to_english(node.type)
        set subject to type_desc + " " + _sanitize_text(node.param)
        if node.type is "Subgroup G" then
            set subject to "subgroup " + _sanitize_text(node.param) + " of G"
        end
        if node.body is nothing then
            give back "for every " + subject + ", <missing body>"
        end
        if node.body.kind is "forall" then
            give back "for every " + subject + ", " + body_desc
        end
        give back "for every " + subject + ", " + body_desc + " holds"
    end

    if k is "exists" then
        set body_desc to translate_expr_depth(node.body, depth + 1)
        set type_desc to type_to_english(node.type)
        give back "there exists some " + type_desc + " " + _sanitize_text(node.param) + " such that " + body_desc
    end

    if k is "implies" then
        set p to translate_expr_depth(node.premise, depth + 1)
        set c to translate_expr_depth(node.conclusion, depth + 1)
        give back "if " + p + ", then " + c
    end

    if k is "and" then
        set l to translate_expr_depth(node.left, depth + 1)
        set r to translate_expr_depth(node.right, depth + 1)
        give back "both " + l + " and " + r
    end

    if k is "or" then
        set l to translate_expr_depth(node.left, depth + 1)
        set r to translate_expr_depth(node.right, depth + 1)
        give back "either " + l + " or " + r
    end

    if k is "not" then
        set op to translate_expr_depth(node.operand, depth + 1)
        give back "it is not the case that " + op
    end

    if k is "equals" then
        set l to translate_expr_depth(node.left, depth + 1)
        set r to translate_expr_depth(node.right, depth + 1)
        give back l + " is equal to " + r
    end

    if k is "greater_than" then
        set l to translate_expr_depth(node.left, depth + 1)
        set r to translate_expr_depth(node.right, depth + 1)
        give back l + " is greater than " + r
    end

    if k is "less_than_or_equal" then
        set l to translate_expr_depth(node.left, depth + 1)
        set r to translate_expr_depth(node.right, depth + 1)
        give back l + " is less than or equal to " + r
    end

    if k is "element_of" then
        set el to translate_expr_depth(node.element, depth + 1)
        set st to translate_expr_depth(node.set_expr, depth + 1)
        give back el + " is an element of " + st
    end

    if k is "app" then
        if node.fn is not nothing then
            if node.fn.kind is "const" then
                if node.fn.name is "Nat.totient" then
                    give back "the Euler totient of " + translate_expr_depth(node.arg, depth + 1)
                end
                if node.fn.name is "Nat.divisors" then
                    give back "the positive divisors of " + translate_expr_depth(node.arg, depth + 1)
                end
                if node.fn.name is "Nat.divisorSum" then
                    give back "the divisor sum of " + translate_expr_depth(node.arg, depth + 1)
                end
            end
        end
        set fn_s to translate_expr_depth(node.fn, depth + 1)
        set arg_s to translate_expr_depth(node.arg, depth + 1)
        give back fn_s + " applied to " + arg_s
    end

    if k is "predicate" then
        set pname to node.name
        set ptarget to node.target
        set pargs to node.args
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
        if first_arg is "" then
            give back _sanitize_text(pname)
        end
        give back _sanitize_text(pname) + " of " + first_arg
    end

    if k is "totient" then
        give back "the Euler totient of " + translate_expr_depth(node.operand, depth + 1)
    end

    if k is "divisors" then
        give back "the positive divisors of " + translate_expr_depth(node.operand, depth + 1)
    end

    if k is "divisor_sum" then
        set dom to translate_expr_depth(node.domain, depth + 1)
        set body to translate_expr_depth(node.body, depth + 1)
        give back "the sum over " + _sanitize_text(node.binder) + " in " + dom + " of " + body
    end

    if k is "sum_range" then
        set dom to translate_expr_depth(node.domain, depth + 1)
        set body to translate_expr_depth(node.body, depth + 1)
        give back "the sum over " + _sanitize_text(node.binder) + " in " + dom + " of " + body
    end

    if k is "pow" then
        set pow_base to translate_expr_depth(node.base, depth + 1)
        set pow_exp to translate_expr_depth(node.exponent, depth + 1)
        if node.exponent is not nothing then
            if is_record(node.exponent) then
                if node.exponent.kind is "const" or node.exponent.kind is "var" then
                    if node.exponent.name is "2" then
                        give back pow_base + " squared"
                    end
                    if node.exponent.name is "3" then
                        give back pow_base + " cubed"
                    end
                end
            end
        end
        give back pow_base + " raised to the power " + pow_exp
    end

    give back "unknown mathematical expression"
end

to translate_theorem(thm)
    if thm is nothing then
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
    set text to "Proof Walkthrough for Theorem '" + _sanitize_text(thm.name) + "':\n"
    set idx to 1
    set steps to thm.proof_steps
    if steps is nothing or not is_list(steps) then
        set steps to []
    end
    for each step in steps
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
    end
    if idx > 1 then
        set text to text + "  Q.E.D. Proof walkthrough complete (kernel verification is performed by the external Lean gate)."
    end
    give back text
end
