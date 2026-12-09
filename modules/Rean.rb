// Rean: Lean 4 <-> Redblue Plain-English Mathematical Bridge
// Pure Redblue implementation

module Rean
    to version()
        give back "0.1.0"
    end

    to info()
        give back "Rean: Lean 4 <-> Redblue Plain-English Mathematical Bridge (v0.1.0)"
    end

    // Context-appropriate escaping for callers that render translation text in HTML.
    to escape_html(text)
        if not is_text(text) then
            give back ""
        end
        set out to regex_replace(text, "&", "&amp;")
        set out to regex_replace(out, "<", "&lt;")
        set out to regex_replace(out, ">", "&gt;")
        set out to regex_replace(out, "\"", "&quot;")
        set out to regex_replace(out, "'", "&#39;")
        give back out
    end

    // AST Constructors
    to make_var(name)
        give back { kind: "var", name: name }
    end

    to make_const(name)
        give back { kind: "const", name: name }
    end

    to make_sort(name)
        give back { kind: "sort", name: name }
    end

    to make_app(fn_expr, arg_expr)
        give back { kind: "app", fn: fn_expr, arg: arg_expr }
    end

    to make_lambda(param, type_name, body)
        give back { kind: "lambda", param: param, type: type_name, body: body }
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

    to make_element_of(element, set_expr)
        give back { kind: "element_of", element: element, set_expr: set_expr }
    end

    to make_predicate(name, target)
        give back { kind: "predicate", name: name, target: target }
    end

    to make_divisor_sum(binder, domain, body)
        give back { kind: "divisor_sum", binder: binder, domain: domain, body: body }
    end

    to make_sum_range(binder, domain, body)
        give back { kind: "sum_range", binder: binder, domain: domain, body: body }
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
        give back { kind: "theorem", name: name, params: params, statement: statement, proof_steps: proof_steps }
    end

    to make_tactic_step(tactic, explanation)
        give back { kind: "tactic_step", tactic: tactic, explanation: explanation }
    end

    // Small text and type helpers
    to _sanitize_text(text)
        if text is nothing then
            give back ""
        end
        if not is_text(text) then
            give back ""
        end
        set out to regex_replace(text, "[\\x00-\\x1F\\x7F-\\x9F\\u00A0\\u00AD\\u1680\\u2000-\\u200F\\u2028-\\u202F\\u205F\\u2060-\\u206F\\u3000\\uFEFF]", " ")
        set out to regex_replace(out, "\\p" + "{" + "Cf" + "}", " ")
        set out to regex_replace(out, "<([A-Za-z!/][^>]{0,512})>", "&lt;$1&gt;")
        give back regex_replace(out, "<([A-Za-z!/])", "&lt;$1")
    end

    to _strip_ignorable(text)
        if not is_text(text) then
            give back ""
        end
        set out to regex_replace(text, "[\\x00-\\x1F\\x7F-\\x9F\\u00A0\\u00AD\\u1680\\u2000-\\u200F\\u2028-\\u202F\\u205F\\u2060-\\u206F\\u3000\\uFEFF]", "")
        give back regex_replace(out, "\\p" + "{" + "Cf" + "}", "")
    end

    to _neutralize_html_tags(text)
        if not is_text(text) then
            give back ""
        end
        give back regex_replace(text, "<([A-Za-z/!?])", "&lt;$1")
    end

    to _safe_display_name(name)
        if name is nothing then
            give back ""
        end
        if not is_text(name) then
            give back "<invalid theorem name>"
        end
        if length(name) > 512 then
            give back "<oversized theorem name>"
        end
        give back _neutralize_html_tags(_sanitize_text(name))
    end

    to _text_size(value)
        if not is_text(value) then
            give back 0
        end
        give back length(value)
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
        give back regex_is_match(name, "^[A-Za-z_][A-Za-z0-9_]*(\\.[A-Za-z0-9_]+)*$")
    end

    to _is_safe_finset_const(name)
        if not is_text(name) then
            give back no
        end
        if name is "{}" then
            give back yes
        end
        if regex_is_match(name, "^\\{[0-9]+(, [0-9]+)*\\}$") then
            give back yes
        end
        if regex_is_match(name, "^\\[[0-9]+(, [0-9]+)*\\]$") then
            give back yes
        end
        if starts_with(name, "range ") then
            give back _is_valid_identifier(regex_replace(name, "^range ", ""))
        end
        give back no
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
            give back _is_safe_finset_const(domain.name)
        end
        if domain.kind is "app" then
            set fn to domain.fn
            set arg to domain.arg
            if fn is nothing or not is_record(fn) then
                give back no
            end
            if not (fn.kind is "const" or fn.kind is "var") then
                give back no
            end
            if not _is_valid_identifier(fn.name) then
                give back no
            end
            if arg is nothing or not is_record(arg) then
                give back no
            end
            if arg.kind is "var" then
                give back _is_valid_identifier(arg.name)
            end
            if arg.kind is "const" then
                give back _is_safe_finset_const(arg.name)
            end
        end
        give back no
    end

    to _arg_text(arg, depth)
        if arg is nothing then
            give back ""
        end
        if is_text(arg) then
            give back _sanitize_text(arg)
        end
        give back Rean._translate_depth(arg, depth + 1)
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

    to _translate_implies(conclusion_text, premise_node, depth)
        set premise_text to Rean._translate_depth(premise_node, depth + 1)
        give back "if " + premise_text + ", then " + conclusion_text
    end

    to _translate_and(left_text, right_node, depth)
        set right_text to Rean._translate_depth(right_node, depth + 1)
        give back "both " + left_text + " and " + right_text
    end

    to _translate_or(left_text, right_node, depth)
        set right_text to Rean._translate_depth(right_node, depth + 1)
        give back "either " + left_text + " or " + right_text
    end

    to _translate_equals(left_text, right_node, depth)
        set right_text to Rean._translate_depth(right_node, depth + 1)
        give back left_text + " is equal to " + right_text
    end

    to _translate_sub(left_text, right_node, depth)
        set right_text to Rean._translate_depth(right_node, depth + 1)
        give back left_text + " minus " + right_text
    end

    to _translate_mul(left_text, left_is_sub, right_node, depth)
        set right_text to Rean._translate_depth(right_node, depth + 1)
        set left_out to left_text
        if left_is_sub then
            set left_out to "(" + left_text + ")"
        end
        set right_out to right_text
        if right_node is not nothing and is_record(right_node) and right_node.kind is "sub" then
            set right_out to "(" + right_text + ")"
        end
        give back left_out + " multiplied by " + right_out
    end

    to _translate_greater_than(left_text, right_node, depth)
        set right_text to Rean._translate_depth(right_node, depth + 1)
        give back left_text + " is greater than " + right_text
    end

    to _translate_less_than_or_equal(left_text, right_node, depth)
        set right_text to Rean._translate_depth(right_node, depth + 1)
        give back left_text + " is less than or equal to " + right_text
    end

    to _translate_element_of(element_text, set_node, depth)
        set set_text to Rean._translate_depth(set_node, depth + 1)
        give back element_text + " is an element of " + set_text
    end

    to _translate_app(fn_text, arg_node, depth)
        set arg_text to Rean._translate_depth(arg_node, depth + 1)
        give back fn_text + " applied to " + arg_text
    end

    to _translate_pow(base_text, base_node, exponent_node, depth)
        set pow_exp to Rean._translate_depth(exponent_node, depth + 1)
        set res to base_text + " raised to the power " + pow_exp
        set pow_base_needs_parens to no
        if base_node is not nothing then
            if is_record(base_node) then
                set pow_base_kind to base_node.kind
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
        if exponent_node is not nothing then
            if is_record(exponent_node) then
                if exponent_node.kind is "const" or exponent_node.kind is "var" then
                    if exponent_node.name is "2" then
                        set res to base_text + " squared"
                        if pow_base_needs_parens then
                            set res to "the square of (" + base_text + ")"
                        end
                    end
                    if exponent_node.name is "3" then
                        set res to base_text + " cubed"
                        if pow_base_needs_parens then
                            set res to "the cube of (" + base_text + ")"
                        end
                    end
                end
            end
        end
        if not (exponent_node is not nothing and is_record(exponent_node) and (exponent_node.kind is "const" or exponent_node.kind is "var") and (exponent_node.name is "2" or exponent_node.name is "3")) then
            if pow_base_needs_parens then
                set res to "the value (" + base_text + ") raised to the power " + pow_exp
            end
        end
        give back res
    end

    to _translate_sum(binder, domain_text, body_node, depth)
        set body_text to Rean._translate_depth(body_node, depth + 1)
        give back "the sum over " + _sanitize_text(binder) + " in " + domain_text + " of " + body_text
    end

    to _translate_padic(base_text, operand_node, depth)
        set operand_text to Rean._translate_depth(operand_node, depth + 1)
        give back "the p-adic valuation at " + base_text + " of " + operand_text
    end

    to _translate_factorial(base_text, operand_node, depth)
        set operand_text to Rean._translate_depth(operand_node, depth + 1)
        give back "the p-adic valuation at " + base_text + " of the factorial of " + operand_text
    end

    to _translate_floor_div(numerator_text, denominator_node, depth)
        set denominator_text to Rean._translate_depth(denominator_node, depth + 1)
        give back "the floor of " + numerator_text + " divided by " + denominator_text
    end

    to _translate_triangle(a_text, b_text, c_text)
        give back "the triangle with side lengths " + a_text + ", " + b_text + ", and hypotenuse " + c_text + " forms a right triangle"
    end

    // Exact argument arity for the predefined predicates. A result of 0 means
    // the predicate has no fixed arity and keeps the generic fallback.
    to _predicate_arity(name)
        if name is "Dvd" or name is "Nat.dvd" or name is "Nat.Dvd" then
            give back 2
        end
        if name is "Gcd" or name is "Nat.gcd" then
            give back 2
        end
        if name is "Coprime" or name is "Nat.Coprime" then
            give back 2
        end
        if name is "ModEq" or name is "Nat.ModEq" then
            give back 3
        end
        if name is "Prime" or name is "Nat.Prime" or name is "Irrational" or name is "Even" or name is "Odd" then
            give back 1
        end
        if name is "IsRightTriangle" then
            give back 3
        end
        give back 0
    end

    // Translation Engine
    to type_to_english(type_name)
        if type_name is nothing then
            give back "unknown type"
        end
        if not is_text(type_name) then
            give back "unknown type"
        end
        set res to _sanitize_text(type_name)
        if type_name is "Nat" then
            set res to "natural number"
        end
        if type_name is "Int" then
            set res to "integer"
        end
        if type_name is "Real" then
            set res to "real number"
        end
        if type_name is "Complex" then
            set res to "complex number"
        end
        if type_name is "Bool" then
            set res to "boolean value"
        end
        if type_name is "Prop" then
            set res to "proposition"
        end
        if type_name is "Group" then
            set res to "group"
        end
        if type_name is "Subgroup G" then
            set res to "subgroup of G"
        end
        if type_name is "Fin (n + 1)" then
            set res to "pigeon index"
        end
        if type_name is "Function (Fin (n + 1)) (Fin n)" then
            set res to "assignment from n + 1 pigeons to n holes"
        end
        if type_name is "Function (Fin n) Real" then
            set res to "real-valued sequence of length n"
        end
        if type_name is "List Nat" then
            set res to "list of natural numbers"
        end
        if type_name is "Function Nat Int" or type_name is "Nat → Int" or type_name is "Nat -> Int" then
            set res to "integer-valued sequence"
        end
        if type_name is "R" then
            set res to "commutative ring element"
        end
        if type_name is "F" then
            set res to "field element"
        end
        if length(res) is 0 then
            give back "unknown type"
        end
        if length(res) > 256 then
            give back "unknown type"
        end
        give back res
    end

    set _translate_visits to 0
    set _translate_text_total to 0

    to translate(node)
        set _translate_visits to 0
        set _translate_text_total to 0
        give back Rean._translate_depth(node, 0)
    end

    to translate_depth(node, depth)
        set _translate_visits to 0
        set _translate_text_total to 0
        give back Rean._translate_depth(node, depth)
    end

    to _translate_depth(node, depth)
        set _translate_visits to _translate_visits + 1
        if _translate_visits > 10000 then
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

        set res to "unknown mathematical expression"

        if node.kind is "var" then
            set res to _sanitize_text(node.name)
        end
        if node.kind is "const" then
            set res to _sanitize_text(node.name)
        end
        if node.kind is "sort" then
            if node.name is "Prop" then
                set res to "a logical proposition"
            else
                set res to "a mathematical type"
            end
        end
        if node.kind is "forall" then
            set forall_body to Rean._translate_depth(node.body, depth + 1)
            set forall_type to type_to_english(node.type)
            set subject to forall_type + " " + _sanitize_text(node.param)
            if node.type is "Subgroup G" then
                set subject to "subgroup " + _sanitize_text(node.param) + " of G"
            end
            if node.body is nothing then
                set res to "for every " + subject + ", <missing body>"
            else
                if is_record(node.body) then
                    if node.body.kind is "forall" then
                        set res to "for every " + subject + ", " + forall_body
                    else
                        if ends_with(forall_body, " holds") then
                            set res to "for every " + subject + ", " + forall_body
                        else
                            set res to "for every " + subject + ", " + forall_body + " holds"
                        end
                    end
                else
                    if ends_with(forall_body, " holds") then
                        set res to "for every " + subject + ", " + forall_body
                    else
                        set res to "for every " + subject + ", " + forall_body + " holds"
                    end
                end
            end
        end
        if node.kind is "exists" then
            set exists_body to Rean._translate_depth(node.body, depth + 1)
            set exists_type to type_to_english(node.type)
            set res to "there exists some " + exists_type + " " + _sanitize_text(node.param) + " such that " + exists_body
        end
        if node.kind is "implies" then
            set res to _translate_implies(Rean._translate_depth(node.conclusion, depth + 1), node.premise, depth)
        end
        if node.kind is "and" then
            set res to _translate_and(Rean._translate_depth(node.left, depth + 1), node.right, depth)
        end
        if node.kind is "or" then
            set res to _translate_or(Rean._translate_depth(node.left, depth + 1), node.right, depth)
        end
        if node.kind is "not" then
            set not_operand to Rean._translate_depth(node.operand, depth + 1)
            set res to "it is not the case that " + not_operand
        end
        if node.kind is "equals" then
            set res to _translate_equals(Rean._translate_depth(node.left, depth + 1), node.right, depth)
        end
        if node.kind is "sub" then
            set res to _translate_sub(Rean._translate_depth(node.left, depth + 1), node.right, depth)
        end
        if node.kind is "mul" then
            set res to _translate_mul(Rean._translate_depth(node.left, depth + 1), node.left is not nothing and is_record(node.left) and node.left.kind is "sub", node.right, depth)
        end
        if node.kind is "greater_than" then
            set res to _translate_greater_than(Rean._translate_depth(node.left, depth + 1), node.right, depth)
        end
        if node.kind is "less_than_or_equal" then
            set res to _translate_less_than_or_equal(Rean._translate_depth(node.left, depth + 1), node.right, depth)
        end
        if node.kind is "element_of" then
            set res to _translate_element_of(Rean._translate_depth(node.element, depth + 1), node.set_expr, depth)
        end
        if node.kind is "app" then
            if node.fn is not nothing then
                if is_record(node.fn) then
                    if node.fn.kind is "const" then
                        if node.fn.name is "Nat.totient" then
                            set res to "the Euler totient of " + Rean._translate_depth(node.arg, depth + 1)
                        end
                        if node.fn.name is "Nat.divisors" then
                            set res to "the positive divisors of " + Rean._translate_depth(node.arg, depth + 1)
                        end
                        if node.fn.name is "Nat.divisorSum" then
                            set res to "the divisor sum of " + Rean._translate_depth(node.arg, depth + 1)
                        end
                        if node.fn.name is "Nat.factorial" or node.fn.name is "factorial" then
                            set res to "the factorial of " + Rean._translate_depth(node.arg, depth + 1)
                        end
                        if node.fn.name is "Finset.range" then
                            set res to "range " + Rean._translate_depth(node.arg, depth + 1)
                        end
                    end
                end
            end
            if res is "unknown mathematical expression" then
                set res to _translate_app(Rean._translate_depth(node.fn, depth + 1), node.arg, depth)
            end
        end
        if node.kind is "predicate" then
            set pname to node.name
            set ptarget to node.target
            set pargs to node.args
            if pargs is not nothing then
                if not is_list(pargs) then
                    set pargs to nothing
                end
            end
            set expected_arity to _predicate_arity(pname)
            if expected_arity > 0 then
                if pargs is not nothing then
                    if not (length(pargs) is expected_arity) then
                        give back "<invalid " + _sanitize_text(pname) + ": expected exactly " + to_text(expected_arity) + " arguments>"
                    end
                else
                    if pname is "Dvd" or pname is "Nat.dvd" or pname is "Nat.Dvd" or pname is "Gcd" or pname is "Nat.gcd" or pname is "Coprime" or pname is "Nat.Coprime" or pname is "ModEq" or pname is "Nat.ModEq" then
                        give back "<invalid " + _sanitize_text(pname) + ": expected exactly " + to_text(expected_arity) + " arguments>"
                    end
                end
            end
            if pname is "Dvd" or pname is "Nat.dvd" or pname is "Nat.Dvd" then
                give back _binary_predicate_text(pname, pargs[0], pargs[1], depth)
            end
            if pname is "Gcd" or pname is "Nat.gcd" then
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
                if pargs is nothing and ptarget is nothing then
                    give back "<invalid " + _sanitize_text(pname) + ": expected exactly 1 argument>"
                end
                set res to first_arg + " is a prime number"
            end
            if pname is "Irrational" then
                if pargs is nothing and ptarget is nothing then
                    give back "<invalid " + _sanitize_text(pname) + ": expected exactly 1 argument>"
                end
                set res to first_arg + " is an irrational number"
            end
            if pname is "Even" then
                if pargs is nothing and ptarget is nothing then
                    give back "<invalid " + _sanitize_text(pname) + ": expected exactly 1 argument>"
                end
                set res to first_arg + " is an even integer"
            end
            if pname is "Odd" then
                if pargs is nothing and ptarget is nothing then
                    give back "<invalid " + _sanitize_text(pname) + ": expected exactly 1 argument>"
                end
                set res to first_arg + " is an odd integer"
            end
            if pname is "IsRightTriangle" then
                if pargs is nothing then
                    if node.a is nothing or node.b is nothing or node.c is nothing then
                        give back "<invalid " + _sanitize_text(pname) + ": expected exactly 3 arguments>"
                    end
                end
                if pargs is not nothing then
                    set res to _translate_triangle(_arg_text(pargs[0], depth), _arg_text(pargs[1], depth), _arg_text(pargs[2], depth))
                else
                    set res to _translate_triangle(_arg_text(node.a, depth), _arg_text(node.b, depth), _arg_text(node.c, depth))
                end
            end
            if pname is "Coprime" or pname is "Nat.Coprime" then
                set res to _arg_text(pargs[0], depth) + " and " + _arg_text(pargs[1], depth) + " are coprime"
            end
            if pname is "ModEq" or pname is "Nat.ModEq" then
                set res to _arg_text(pargs[0], depth) + " is congruent to " + _arg_text(pargs[1], depth) + " modulo " + _arg_text(pargs[2], depth)
            end
            if res is "unknown mathematical expression" then
                if first_arg is "" then
                    set res to _sanitize_text(pname)
                else
                    set res to _sanitize_text(pname) + " of " + first_arg
                end
            end
        end
        if node.kind is "totient" then
            set res to "the Euler totient of " + Rean._translate_depth(node.operand, depth + 1)
        end
        if node.kind is "divisors" then
            set res to "the positive divisors of " + Rean._translate_depth(node.operand, depth + 1)
        end
        if node.kind is "divisor_sum" then
            set res to _translate_sum(node.binder, Rean._translate_depth(node.domain, depth + 1), node.body, depth)
        end
        if node.kind is "sum_range" then
            set res to _translate_sum(node.binder, Rean._translate_depth(node.domain, depth + 1), node.body, depth)
        end
        if node.kind is "finset_sum" then
            set res to _translate_sum(node.binder, Rean._translate_depth(node.domain, depth + 1), node.body, depth)
        end
        if node.kind is "padic_val" then
            set res to _translate_padic(Rean._translate_depth(node.base, depth + 1), node.operand, depth)
        end
        if node.kind is "factorial_val" then
            set res to _translate_factorial(Rean._translate_depth(node.base, depth + 1), node.operand, depth)
        end
        if node.kind is "floor_div" then
            set res to _translate_floor_div(Rean._translate_depth(node.numerator, depth + 1), node.denominator, depth)
        end
        if node.kind is "pow" then
            set res to _translate_pow(Rean._translate_depth(node.base, depth + 1), node.base, node.exponent, depth)
        end

        if _translate_visits > 10000 then
            give back "<maximum AST node budget exceeded>"
        end
        set _translate_text_total to _translate_text_total + length(res)
        if _translate_text_total > 1048576 then
            give back "<maximum translation size exceeded>"
        end
        give back res
    end

    to translate_theorem(thm)
        if thm is nothing then
            give back "Theorem: unavailable"
        end
        if not is_record(thm) then
            give back "Theorem: unavailable"
        end
        set header to "Theorem '" + _safe_display_name(thm.name) + "': "
        set ast_check to Rean.validate_ast(thm.statement)
        if not ast_check.valid then
            give back header + "<invalid statement: " + _sanitize_text(ast_check.error) + ">"
        end
        set stmt to Rean.translate_depth(thm.statement, 0)
        give back header + stmt
    end

    to explain_proof(thm)
        if thm is nothing then
            give back "Proof Walkthrough: unavailable"
        end
        if not is_record(thm) then
            give back "Proof Walkthrough: unavailable"
        end
        set text to "Proof Walkthrough for Theorem '" + _safe_display_name(thm.name) + "':\n"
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
                            set tactic to _neutralize_html_tags(_sanitize_text(step.tactic))
                            set explanation to _neutralize_html_tags(_sanitize_text(step.explanation))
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

    // AST validation (iterative, bounded, and complete for every supported kind)
    to _is_valid_kind(kind)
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
            if not _is_valid_kind(k) then
                give back { valid: no, error: "Unrecognized AST node kind: " + _sanitize_text(to_text(k)) }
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
                if not _is_valid_identifier(_sanitize_text(current.param)) then
                    give back { valid: no, error: "Malformed " + k + " node: parameter is not a valid identifier" }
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
                if not _is_valid_identifier(_sanitize_text(current.binder)) then
                    give back { valid: no, error: "Malformed divisor_sum node: binder is not a valid identifier" }
                end
                if current.domain is nothing or current.body is nothing then
                    give back { valid: no, error: "Malformed divisor_sum node: missing domain or body" }
                end
                if not _is_safe_finset_domain(current.domain) then
                    give back { valid: no, error: "Malformed divisor_sum node: domain must be a variable or a finite numeric set" }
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
                if not _is_valid_identifier(_sanitize_text(current.binder)) then
                    give back { valid: no, error: "Malformed sum_range node: binder is not a valid identifier" }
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
                if not _is_valid_identifier(_sanitize_text(current.binder)) then
                    give back { valid: no, error: "Malformed finset_sum node: binder is not a valid identifier" }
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
                set expected_arity to _predicate_arity(current.name)
                if expected_arity > 0 then
                    if current.args is not nothing then
                        if not is_list(current.args) then
                            give back { valid: no, error: "Malformed predicate node: args must be a list" }
                        end
                        if not (length(current.args) is expected_arity) then
                            give back { valid: no, error: "Malformed predicate node: " + _sanitize_text(current.name) + " requires exactly " + to_text(expected_arity) + " arguments" }
                        end
                    else
                        if current.name is "Dvd" or current.name is "Nat.dvd" or current.name is "Nat.Dvd" or current.name is "Gcd" or current.name is "Nat.gcd" or current.name is "Coprime" or current.name is "Nat.Coprime" or current.name is "ModEq" or current.name is "Nat.ModEq" then
                            give back { valid: no, error: "Malformed predicate node: " + _sanitize_text(current.name) + " requires exactly " + to_text(expected_arity) + " arguments" }
                        end
                    end
                end
                set has_payload to no
                if current.target is nothing then
                    set has_payload to has_payload
                else
                    if not is_text(current.target) then
                        give back { valid: no, error: "Malformed predicate node: target must be text" }
                    end
                    if length(current.target) > 4096 then
                        give back { valid: no, error: "Malformed predicate node: target exceeds the maximum length" }
                    end
                    set has_payload to yes
                end
                if current.args is nothing then
                    set has_payload to has_payload
                else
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
                if current.a is nothing then
                    set has_payload to has_payload
                else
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
        set safe to trim(_sanitize_text(entry))
        give back trim(regex_replace(safe, "\\s*:.*$", ""))
    end

    to _extract_param_type(entry)
        set safe to trim(_sanitize_text(entry))
        if not regex_is_match(safe, ":") then
            give back ""
        end
        give back trim(regex_replace(safe, "^[^:]*:\\s*", ""))
    end

    to _is_valid_param_entry(entry)
        if not _is_nonempty_text(entry) then
            give back no
        end
        if length(entry) > 512 then
            give back no
        end
        set safe to trim(_sanitize_text(entry))
        if not regex_is_match(safe, ":") then
            give back no
        end
        if not _is_valid_identifier(_extract_param_name(safe)) then
            give back no
        end
        if not _is_nonempty_text(_extract_param_type(safe)) then
            give back no
        end
        give back yes
    end

    to _type_atom_paren(text)
        set t to trim(text)
        if length(t) is 0 then
            give back ""
        end
        if regex_is_match(t, "^[A-Za-z0-9_.]+$") then
            give back t
        end
        if starts_with(t, "(") and ends_with(t, ")") then
            give back t
        end
        give back "(" + t + ")"
    end

    to _normalize_type_text(text)
        if not is_text(text) then
            give back ""
        end
        set t to trim(regex_replace(_sanitize_text(text), "[ \t\r\n]+", " "))
        set t to regex_replace(t, "→", "->")
        set parts to split(t, "->")
        if length(parts) <= 1 then
            give back t
        end
        set index to length(parts) - 1
        set acc to _type_atom_paren(parts[index])
        set index to index - 1
        while index >= 0
            set acc to "Function " + _type_atom_paren(parts[index]) + " " + acc
            set index to index - 1
        end
        give back acc
    end

    to _is_sort_type(type_text)
        set t to _normalize_type_text(type_text)
        if t is "Prop" then
            give back yes
        end
        if regex_is_match(t, "^Type( [A-Za-z0-9_.]+)?$") then
            give back yes
        end
        if regex_is_match(t, "^Sort( [A-Za-z0-9_.]+)?$") then
            give back yes
        end
        give back no
    end

    to _find_param_index(names, needle)
        set i to 0
        while i < length(names)
            if names[i] is needle then
                give back i
            end
            set i to i + 1
        end
        give back -1
    end

    to _is_simple_identifier(name)
        if not _is_valid_identifier(name) then
            give back no
        end
        give back regex_is_match(name, "^[A-Za-z_][A-Za-z0-9_]*$")
    end

    to _is_typeclass_binder(type_text)
        set t to _normalize_type_text(type_text)
        give back regex_is_match(t, "^(Group|CommRing|Field|Ring|AddCommGroup|AddGroup|Module|Fintype|TopologicalSpace)( |$)")
    end

    to _binder_type_drift(name, declared_type, binder_type)
        if not _is_nonempty_text(declared_type) then
            give back "Theorem statement binder '" + name + "' has no declared type"
        end
        if not _is_nonempty_text(binder_type) then
            give back "Theorem statement binder '" + name + "' is missing its type"
        end
        set normalized_declared to _normalize_type_text(declared_type)
        set normalized_binder to _normalize_type_text(binder_type)
        if normalized_declared is normalized_binder then
            give back ""
        end
        if _is_sort_type(normalized_declared) and not (normalized_declared is "Prop") and _is_typeclass_binder(normalized_binder) then
            give back ""
        end
        give back "Theorem statement binder '" + name + "' has type '" + _sanitize_text(binder_type) + "' but the declaration specifies type '" + _sanitize_text(declared_type) + "'"
    end

    to _normalize_expr_text(text)
        if not is_text(text) then
            give back ""
        end
        set out to _sanitize_text(text)
        set out to regex_replace(out, "\\bNat\\.", "")
        set out to regex_replace(out, "\\b([A-Za-z_][A-Za-z0-9_]*)\\.Coprime\\b", "Coprime $1")
        set out to regex_replace(out, "\\bDvd\\b", "dvd")
        set out to regex_replace(out, "∣", "dvd")
        set out to regex_replace(out, "∧", "and")
        set out to regex_replace(out, "∨", "or")
        set out to regex_replace(out, "¬", "not")
        set out to regex_replace(out, "→", "->")
        set out to regex_replace(out, "[ \\t\\r\\n]+", "")
        give back out
    end

    to _canon_list(args)
        set out to ""
        if not is_list(args) then
            give back out
        end
        set i to 0
        while i < length(args)
            set arg to args[i]
            if is_record(arg) then
                set out to out + _canon_expr(arg)
            else
                if is_text(arg) then
                    set out to out + _sanitize_text(arg)
                end
            end
            set i to i + 1
        end
        give back out
    end

    to _canon_expr(node)
        if node is nothing or not is_record(node) then
            give back ""
        end
        set k to node.kind
        if k is "var" or k is "const" or k is "sort" then
            give back _sanitize_text(node.name)
        end
        if k is "app" then
            give back _canon_expr(node.fn) + " " + _canon_expr(node.arg)
        end
        if k is "predicate" then
            set pname to _normalize_expr_text(node.name)
            set payload to _canon_list(node.args)
            if length(payload) is 0 and is_text(node.target) then
                set payload to _sanitize_text(node.target)
            end
            if length(payload) is 0 and is_text(node.a) then
                set payload to _sanitize_text(node.a) + _sanitize_text(node.b) + _sanitize_text(node.c)
            end
            if pname is "dvd" then
                set args to node.args
                if is_list(args) and length(args) >= 2 then
                    give back _canon_expr(args[0]) + "dvd" + _canon_expr(args[1])
                end
            end
            give back pname + payload
        end
        if k is "equals" then
            give back _canon_expr(node.left) + "=" + _canon_expr(node.right)
        end
        if k is "greater_than" then
            give back _canon_expr(node.right) + "<" + _canon_expr(node.left)
        end
        if k is "less_than_or_equal" then
            give back _canon_expr(node.left) + "<=" + _canon_expr(node.right)
        end
        if k is "and" then
            give back _canon_expr(node.left) + "and" + _canon_expr(node.right)
        end
        if k is "or" then
            give back _canon_expr(node.left) + "or" + _canon_expr(node.right)
        end
        if k is "not" then
            give back "not" + _canon_expr(node.operand)
        end
        if k is "implies" then
            give back _canon_expr(node.premise) + "->" + _canon_expr(node.conclusion)
        end
        if k is "mul" then
            give back _canon_expr(node.left) + "*" + _canon_expr(node.right)
        end
        if k is "sub" then
            give back _canon_expr(node.left) + "-" + _canon_expr(node.right)
        end
        if k is "pow" then
            give back _canon_expr(node.base) + "^" + _canon_expr(node.exponent)
        end
        if k is "element_of" then
            give back _canon_expr(node.element) + "in" + _canon_expr(node.set_expr)
        end
        if k is "forall" or k is "exists" or k is "lambda" then
            give back k + _sanitize_text(node.param) + ":" + _sanitize_text(node.type) + "." + _canon_expr(node.body)
        end
        if k is "sum_range" or k is "finset_sum" or k is "divisor_sum" then
            give back k + _sanitize_text(node.binder) + "in" + _canon_expr(node.domain) + "." + _canon_expr(node.body)
        end
        set fallback to ""
        if is_text(node.name) then
            set fallback to _sanitize_text(node.name)
        end
        give back fallback
    end

    to _ast_children(node)
        set children to []
        if node is nothing or not is_record(node) then
            give back children
        end
        set k to node.kind
        if k is "forall" or k is "exists" or k is "lambda" then
            if node.body is not nothing then
                set children to push(children, node.body)
            end
        end
        if k is "implies" then
            if node.premise is not nothing then
                set children to push(children, node.premise)
            end
            if node.conclusion is not nothing then
                set children to push(children, node.conclusion)
            end
        end
        if k is "and" or k is "or" or k is "equals" or k is "sub" or k is "greater_than" or k is "less_than_or_equal" or k is "mul" then
            if node.left is not nothing then
                set children to push(children, node.left)
            end
            if node.right is not nothing then
                set children to push(children, node.right)
            end
        end
        if k is "not" or k is "totient" or k is "divisors" then
            if node.operand is not nothing then
                set children to push(children, node.operand)
            end
        end
        if k is "element_of" then
            if node.element is not nothing then
                set children to push(children, node.element)
            end
            if node.set_expr is not nothing then
                set children to push(children, node.set_expr)
            end
        end
        if k is "app" then
            if node.fn is not nothing then
                set children to push(children, node.fn)
            end
            if node.arg is not nothing then
                set children to push(children, node.arg)
            end
        end
        if k is "sum_range" or k is "finset_sum" or k is "divisor_sum" then
            if node.domain is not nothing then
                set children to push(children, node.domain)
            end
            if node.body is not nothing then
                set children to push(children, node.body)
            end
        end
        if k is "padic_val" or k is "factorial_val" then
            if node.base is not nothing then
                set children to push(children, node.base)
            end
            if node.operand is not nothing then
                set children to push(children, node.operand)
            end
        end
        if k is "floor_div" then
            if node.numerator is not nothing then
                set children to push(children, node.numerator)
            end
            if node.denominator is not nothing then
                set children to push(children, node.denominator)
            end
        end
        if k is "pow" then
            if node.base is not nothing then
                set children to push(children, node.base)
            end
            if node.exponent is not nothing then
                set children to push(children, node.exponent)
            end
        end
        if k is "predicate" and is_list(node.args) then
            set i to 0
            while i < length(node.args)
                if is_record(node.args[i]) then
                    set children to push(children, node.args[i])
                end
                set i to i + 1
            end
        end
        give back children
    end

    to _collect_forall_binders(node, acc)
        if node is nothing or not is_record(node) then
            give back acc
        end
        if node.kind is "forall" then
            set acc to push(acc, { name: _sanitize_text(node.param), type: _sanitize_text(node.type) })
        end
        set children to _ast_children(node)
        set i to 0
        while i < length(children)
            set acc to _collect_forall_binders(children[i], acc)
            set i to i + 1
        end
        give back acc
    end

    to _collect_implies_premises(node, acc)
        if node is nothing or not is_record(node) then
            give back acc
        end
        if node.kind is "implies" then
            if node.premise is not nothing then
                set acc to push(acc, node.premise)
            end
        end
        set children to _ast_children(node)
        set i to 0
        while i < length(children)
            set acc to _collect_implies_premises(children[i], acc)
            set i to i + 1
        end
        give back acc
    end

    to _collect_free_simple_vars(node, bound, acc)
        if node is nothing or not is_record(node) then
            give back acc
        end
        set k to node.kind
        if k is "var" then
            set name to _sanitize_text(node.name)
            if _is_simple_identifier(name) and not contains(bound, name) then
                set acc to push(acc, name)
            end
            give back acc
        end
        if k is "forall" or k is "exists" or k is "lambda" then
            set inner to push(bound, _sanitize_text(node.param))
            give back _collect_free_simple_vars(node.body, inner, acc)
        end
        if k is "sum_range" or k is "finset_sum" or k is "divisor_sum" then
            set acc to _collect_free_simple_vars(node.domain, bound, acc)
            set inner to push(bound, _sanitize_text(node.binder))
            give back _collect_free_simple_vars(node.body, inner, acc)
        end
        set children to _ast_children(node)
        set i to 0
        while i < length(children)
            set acc to _collect_free_simple_vars(children[i], bound, acc)
            set i to i + 1
        end
        give back acc
    end

    to _text_mentions_identifier(text, name)
        if not is_text(text) or not _is_simple_identifier(name) then
            give back no
        end
        if text is name then
            give back yes
        end
        give back regex_is_match(text, "(^|[^A-Za-z0-9_])" + name + "([^A-Za-z0-9_]|$)")
    end

    to _expr_mentions_identifier(node, name)
        if is_text(node) then
            give back _text_mentions_identifier(node, name)
        end
        if node is nothing or not is_record(node) then
            give back no
        end
        if is_text(node.name) and _text_mentions_identifier(node.name, name) then
            give back yes
        end
        if is_text(node.param) and _text_mentions_identifier(node.param, name) then
            give back yes
        end
        if is_text(node.target) and _text_mentions_identifier(node.target, name) then
            give back yes
        end
        if is_text(node.a) and _text_mentions_identifier(node.a, name) then
            give back yes
        end
        if is_text(node.b) and _text_mentions_identifier(node.b, name) then
            give back yes
        end
        if is_text(node.c) and _text_mentions_identifier(node.c, name) then
            give back yes
        end
        if is_list(node.args) then
            set i to 0
            while i < length(node.args)
                if _expr_mentions_identifier(node.args[i], name) then
                    give back yes
                end
                set i to i + 1
            end
        end
        set children to _ast_children(node)
        set i to 0
        while i < length(children)
            if _expr_mentions_identifier(children[i], name) then
                give back yes
            end
            set i to i + 1
        end
        give back no
    end

    to _premise_matches_type(premises, type_text)
        set want to _normalize_expr_text(type_text)
        if length(want) is 0 then
            give back no
        end
        set i to 0
        while i < length(premises)
            if _normalize_expr_text(_canon_expr(premises[i])) is want then
                give back yes
            end
            set i to i + 1
        end
        give back no
    end

    to _premises_mention(premises, name)
        set i to 0
        while i < length(premises)
            if _expr_mentions_identifier(premises[i], name) then
                give back yes
            end
            set i to i + 1
        end
        give back no
    end

    to _binder_is_bound(binders, name)
        set i to 0
        while i < length(binders)
            if binders[i].name is name then
                give back yes
            end
            set i to i + 1
        end
        give back no
    end

    to _contains_forbidden_tactic(tactic)
        if not is_text(tactic) then
            give back no
        end
        set scanned to _strip_ignorable(tactic)
        give back regex_is_match(scanned, "(?i)\\b(sorry|admit|sorryax|native_decide|ofreducebool|implemented_by|axiom|constant|opaque|unsafe|extern)\\b")
    end

    // Auditor: structural checks only. Kernel verification lives in the Lean gate.
    to audit(thm)
        if thm is nothing then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem is empty" }
        end

        if not is_record(thm) then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem is not a record" }
        end

        if not _is_nonempty_text(thm.name) then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Missing theorem name" }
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
        set param_types to []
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
            if _find_param_index(param_names, param_name) >= 0 then
                give back { sound: no, kernel_verified: no, verification: "structural", reason: "Duplicate theorem parameter identifier '" + param_name + "'" }
            end
            set param_type to _extract_param_type(param_entry)
            if not _is_nonempty_text(param_type) then
                give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem parameter '" + param_name + "' is missing a declared type" }
            end
            set param_names to push(param_names, param_name)
            set param_types to push(param_types, param_type)
            set pindex to pindex + 1
        end

        if thm.statement is nothing then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Missing formal statement" }
        end

        set ast_check to validate_ast(thm.statement)
        if not ast_check.valid then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: _sanitize_text("Invalid theorem statement AST: " + to_text(ast_check.error)) }
        end

        if thm.proof_steps is nothing or not is_list(thm.proof_steps) or length(thm.proof_steps) is 0 then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Proof body is empty (unproved conjecture)" }
        end

        if length(thm.proof_steps) > 2048 then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Proof body exceeds the maximum step count" }
        end

        set free_vars to _collect_free_simple_vars(thm.statement, [], [])
        if length(free_vars) > 0 then
            give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem statement contains unbound free variable '" + _sanitize_text(free_vars[0]) + "'" }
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
            if _contains_forbidden_tactic(step.tactic) then
                give back { sound: no, kernel_verified: no, verification: "structural", reason: "Proof contains a forbidden trust escape (sorry/admit/native_decide/axiom/unsafe/etc.)" }
            end
            set i to i + 1
        end

        set binder to thm.statement
        set binder_depth to 0
        while binder is not nothing and is_record(binder) and binder.kind is "forall" and binder_depth < 256
            set binder_name to _sanitize_text(binder.param)
            set param_index to _find_param_index(param_names, binder_name)
            if param_index < 0 then
                give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem statement binder '" + binder_name + "' is not declared in the theorem parameters" }
            end
            set declared_type to param_types[param_index]
            if _is_nonempty_text(declared_type) and not _is_sort_type(declared_type) then
                if not _is_nonempty_text(binder.type) then
                    give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem statement binder '" + binder_name + "' is missing its type" }
                end
                set normalized_declared to _normalize_type_text(declared_type)
                set normalized_binder to _normalize_type_text(binder.type)
                if not (normalized_declared is normalized_binder) then
                    give back { sound: no, kernel_verified: no, verification: "structural", reason: "Theorem statement binder '" + binder_name + "' has type '" + _sanitize_text(binder.type) + "' but the declaration specifies type '" + _sanitize_text(declared_type) + "'" }
                end
            end
            set binder to binder.body
            set binder_depth to binder_depth + 1
        end

        give back { sound: yes, kernel_verified: no, verification: "structural", reason: "Theorem '" + _sanitize_text(thm.name) + "' passed Rean structural soundness checks (valid statement AST, proof steps present, no sorry/admit or unsafe trust escapes). Lean kernel verification is performed by the external verification gate." }
    end

    // AST round-trip verification
    to _serialize_ast_checked(node)
        set ast_check to Rean.validate_ast(node)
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
        set guarded to Rean._serialize_ast_checked(node)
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
        set guarded to Rean._serialize_ast_checked(node)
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
        give back Rean.roundtrip_ast(node)
    end

    to verify_roundtrip(node)
        give back Rean.verify_roundtrip_ast(node)
    end

    to verify_roundtrip_ast(node)
        if node is nothing then
            give back { ok: no, reason: "Cannot round-trip an empty AST node." }
        end

        set guarded to Rean._serialize_ast_checked(node)
        if not guarded.ok then
            give back { ok: no, reason: _sanitize_text("AST failed validation before round-trip: " + to_text(guarded.error)) }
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
            give back { ok: no, reason: _sanitize_text("Round-tripped AST failed validation: " + to_text(restored_check.error)) }
        end

        set after_text to json.stringify(restored)

        if before_text is after_text then
            give back { ok: yes, reason: "AST round-trip preserved the complete node structure.", ast: restored, text: before_text }
        end

        give back { ok: no, reason: "AST round-trip altered the serialized node structure.", ast: restored, text: before_text }
    end

    export all
end
