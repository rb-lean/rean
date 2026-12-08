// Tests for Legendre's Formula for the Prime Valuation of Factorials component

test "legendre formula theorem mirrors the truncated valuation sum"
    import LegendreFormula as legendre

    set thm to legendre.get_theorem()
    expect thm.name to be "legendre_formula"
    expect thm.params[0] to be "p : Nat"
    expect thm.params[1] to be "n : Nat"

    set p_forall to thm.statement
    expect p_forall.kind to be "forall"
    expect p_forall.param to be "p"
    expect p_forall.type to be "Nat"

    set n_forall to p_forall.body
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set implication to n_forall.body
    expect implication.kind to be "implies"

    set prime_p to implication.premise
    expect prime_p.kind to be "predicate"
    expect prime_p.name to be "Prime"
    expect prime_p.args[0].kind to be "var"
    expect prime_p.args[0].name to be "p"

    set identity to implication.conclusion
    expect identity.kind to be "equals"

    set valuation to identity.left
    expect valuation.kind to be "factorial_val"
    expect valuation.base.kind to be "var"
    expect valuation.base.name to be "p"
    expect valuation.operand.kind to be "var"
    expect valuation.operand.name to be "n"

    set sum_expr to identity.right
    expect sum_expr.kind to be "finset_sum"
    expect sum_expr.binder to be "k"
    expect sum_expr.domain.kind to be "const"
    expect sum_expr.domain.name to be "range n"

    set term to sum_expr.body
    expect term.kind to be "floor_div"
    expect term.numerator.kind to be "var"
    expect term.numerator.name to be "n"
    expect term.denominator.kind to be "pow"
    expect term.denominator.base.kind to be "var"
    expect term.denominator.base.name to be "p"
    expect term.denominator.exponent.kind to be "var"
    expect term.denominator.exponent.name to be "k + 1"
end

test "legendre formula exposes the p-adic valuation and finite sum nodes"
    import LegendreFormula as legendre

    set valuation to legendre.get_padic_valuation()
    expect valuation.kind to be "factorial_val"
    expect valuation.base.name to be "p"
    expect valuation.operand.kind to be "var"
    expect valuation.operand.name to be "n"
    expect legendre.get_factorial_valuation().kind to be "factorial_val"

    set sum_expr to legendre.get_valuation_sum()
    expect sum_expr.kind to be "finset_sum"
    expect sum_expr.binder to be "k"
    expect sum_expr.domain.name to be "range n"
    expect sum_expr.body.kind to be "floor_div"
end

test "legendre formula translates to plain english"
    import Rean as rean
    import LegendreFormula as legendre

    set thm to legendre.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect contains(translation, "legendre_formula") to be yes
    expect contains(translation, "for every natural number p") to be yes
    expect contains(translation, "for every natural number n") to be yes
    expect contains(translation, "p is a prime number") to be yes
    expect contains(translation, "p-adic valuation") to be yes
    expect contains(translation, "factorial of n") to be yes
    expect contains(translation, "sum over k in range n") to be yes
    expect contains(translation, "floor of n divided by") to be yes
    expect contains(translation, "raised to the power k + 1") to be yes
end

test "legendre formula passes the structural soundness audit"
    import Rean as rean
    import LegendreFormula as legendre

    set report to rean.audit(legendre.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "legendre_formula") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no
end

test "legendre formula proof walkthrough follows the Lean induction"
    import Rean as rean
    import LegendreFormula as legendre

    set walk to rean.explain_proof(legendre.get_theorem())

    expect contains(walk, "induction n with") to be yes
    expect contains(walk, "List.range_succ") to be yes
    expect contains(walk, "Nat.lt_pow_self") to be yes
    expect contains(walk, "Nat.succ_div") to be yes
    expect contains(walk, "sum_map_add") to be yes
    expect contains(walk, "legendreSum_succ") to be yes
    expect contains(walk, "omega") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "legendre formula statement survives a JSON AST roundtrip"
    import Rean as rean
    import LegendreFormula as legendre

    set statement to legendre.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.kind to be "forall"
    expect restored.body.body.kind to be "implies"
    expect restored.body.body.conclusion.kind to be "equals"
    expect restored.body.body.conclusion.left.kind to be "factorial_val"
    expect restored.body.body.conclusion.right.kind to be "finset_sum"
    expect restored.body.body.conclusion.right.binder to be "k"
    expect restored.body.body.conclusion.right.domain.name to be "range n"
    expect restored.body.body.conclusion.right.body.kind to be "floor_div"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "legendre formula module exposes its own roundtrip verification"
    import LegendreFormula as legendre

    set report to legendre.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "p"
    expect contains(report.text, "\"factorial_val\"") to be yes
    expect contains(report.text, "\"finset_sum\"") to be yes
    expect contains(report.text, "\"floor_div\"") to be yes
end

test "legendre formula validator rejects malformed valuation nodes"
    import Rean as rean

    set missing_operand to rean.validate_ast({ kind: "padic_val", base: { kind: "var", name: "p" } })
    expect missing_operand.valid to be no
    expect contains(missing_operand.error, "padic_val") to be yes

    set missing_body to rean.validate_ast({ kind: "finset_sum", binder: "k", domain: { kind: "const", name: "range n" } })
    expect missing_body.valid to be no
    expect contains(missing_body.error, "finset_sum") to be yes

    set missing_denominator to rean.validate_ast({ kind: "floor_div", numerator: { kind: "var", name: "n" } })
    expect missing_denominator.valid to be no
    expect contains(missing_denominator.error, "floor_div") to be yes

    set missing_fval_operand to rean.validate_ast({ kind: "factorial_val", base: { kind: "var", name: "p" } })
    expect missing_fval_operand.valid to be no
    expect contains(missing_fval_operand.error, "factorial_val") to be yes

    set missing_fval_base to rean.validate_ast({ kind: "factorial_val", operand: { kind: "var", name: "n" } })
    expect missing_fval_base.valid to be no
    expect contains(missing_fval_base.error, "factorial_val") to be yes
end

test "legendre formula Lean source is proof-complete and covers edge cases"
    set lean_src to files_read("lean/legendre_formula.lean")

    // Actual Lean kernel execution and #print axioms parsing happen in
    // ops-core/verify.sh, which type-checks this file before running the
    // Redblue gate. These checks guarantee the source cannot hide placeholders
    // or custom axioms from that gate.
    expect contains(lean_src, "def Prime") to be yes
    expect contains(lean_src, "def factorial : Nat") to be yes
    expect contains(lean_src, "def padicVal") to be yes
    expect contains(lean_src, "def factorialVal") to be yes
    expect contains(lean_src, "def legendreSum") to be yes
    expect contains(lean_src, "theorem sum_map_add") to be yes
    expect contains(lean_src, "theorem legendreSum_succ") to be yes
    expect contains(lean_src, "theorem legendre_formula") to be yes
    expect contains(lean_src, "theorem legendre_formula_prime") to be yes
    expect contains(lean_src, "theorem factorialVal_succ") to be yes
    expect contains(lean_src, "theorem factorialVal_zero") to be yes
    expect contains(lean_src, "theorem legendreSum_zero") to be yes
    expect contains(lean_src, "#print axioms legendre_formula") to be yes
    expect contains(lean_src, "factorialVal p n = legendreSum p n") to be yes
    expect contains(lean_src, "factorialVal 2 0 = 0") to be yes
    expect contains(lean_src, "legendreSum 2 0 = 0") to be yes
    expect contains(lean_src, "factorialVal 2 1 = 0") to be yes
    expect contains(lean_src, "legendreSum 2 1 = 0") to be yes
    expect contains(lean_src, "padicVal 2 12 = 2") to be yes
    expect contains(lean_src, "factorialVal 2 6 = 4") to be yes
    expect contains(lean_src, "legendreSum 2 6 = 4") to be yes
    expect contains(lean_src, "factorialVal 2 10 = 8") to be yes
    expect contains(lean_src, "legendreSum 2 10 = 8") to be yes
    expect contains(lean_src, "factorialVal 3 10 = 4") to be yes
    expect contains(lean_src, "legendreSum 3 10 = 4") to be yes
    expect contains(lean_src, "factorialVal 5 20 = 4") to be yes
    expect contains(lean_src, "legendreSum 5 20 = 4") to be yes
    expect contains(lean_src, "factorialVal 2 10 ≠ 7") to be yes
    expect contains(lean_src, "legendreSum 2 10 ≠ 9") to be yes
    expect contains(lean_src, "factorialVal 2 6 ≠ 3") to be yes
    expect contains(lean_src, "legendreSum 2 6 ≠ 5") to be yes
    expect contains(lean_src, "Lean.collectAxioms") to be yes
    expect contains(lean_src, "unexpected axioms") to be yes
    expect contains(lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
    expect contains(lean_src, "factorial 0 = 1") to be yes
    expect contains(lean_src, "padicVal 2 2 = 1") to be yes
    expect contains(lean_src, "factorialVal 2 2 = 1") to be yes
    expect contains(lean_src, "legendreSum 2 2 = 1") to be yes
    expect contains(lean_src, "factorialVal 2 4 = 3") to be yes
    expect contains(lean_src, "legendreSum 2 4 = 3") to be yes
    expect contains(lean_src, "factorialVal 2 8 = 7") to be yes
    expect contains(lean_src, "legendreSum 2 8 = 7") to be yes
    expect contains(lean_src, "factorialVal 2 10 ≠ 6") to be yes
    expect contains(lean_src, "legendreSum 2 10 ≠ 6") to be yes
    expect contains(lean_src, "factorialVal p n = legendreSum p n") to be yes
    expect contains(lean_src, "padicVal p (Nat.factorial n)") to be no
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
    expect contains(lean_src, "sorryAx") to be no
    expect contains(lean_src, "axiom ") to be no
    expect contains(lean_src, "constant ") to be no
end

test "legendre formula translation resists control-character injection"
    import Rean as rean

    set injected to rean.type_to_english("Nat\nINJECTED")
    expect injected to be "Nat INJECTED"
    expect contains(injected, "\n") to be no

    set tabbed to rean.type_to_english("\tNat")
    expect contains(tabbed, "\t") to be no

    set escaped to rean.type_to_english("Nat\u001b[31mRED")
    expect contains(escaped, "\u001b") to be no

    set line_sep to rean.type_to_english("Nat\u2028INJECTED")
    expect contains(line_sep, "\u2028") to be no
    set para_sep to rean.type_to_english("Nat\u2029INJECTED")
    expect contains(para_sep, "\u2029") to be no
    set zero_width to rean.type_to_english("Nat\u200bINJECTED")
    expect contains(zero_width, "\u200b") to be no
    set bidi_override to rean.type_to_english("Nat\u202eINJECTED")
    expect contains(bidi_override, "\u202e") to be no
    set c1_control to rean.type_to_english("Nat\u009fINJECTED")
    expect contains(c1_control, "\u009f") to be no
    set no_break_space to rean.type_to_english("Nat\u00a0INJECTED")
    expect contains(no_break_space, "\u00a0") to be no
    set byte_order_mark to rean.type_to_english("Nat\ufeffINJECTED")
    expect contains(byte_order_mark, "\ufeff") to be no

    set wrapped to rean.make_forall("n", "Nat\nINJECTED", rean.make_var("n"))
    set translated to rean.translate(wrapped)
    expect contains(translated, "\n") to be no

    set evil_name to "x\u2028FAKE LOG LINE"
    set var_text to rean.translate({ kind: "var", name: evil_name })
    expect contains(var_text, "\u2028") to be no
    set theorem_text to rean.translate_theorem({ kind: "theorem", name: evil_name, statement: rean.make_var("n"), proof_steps: [] })
    expect contains(theorem_text, "\u2028") to be no
end

test "legendre formula translation is total on malformed statement nodes"
    import Rean as rean

    set bad_args to rean.translate({ kind: "predicate", name: "P", args: 42 })
    expect is_text(bad_args) to be yes
    set bad_args_record to rean.translate({ kind: "predicate", name: "P", args: { kind: "var", name: "x" } })
    expect is_text(bad_args_record) to be yes
    set bad_body to rean.translate({ kind: "forall", param: "n", type: "Nat", body: 42 })
    expect is_text(bad_body) to be yes
    expect contains(bad_body, "unknown mathematical expression") to be yes
    set bad_app to rean.translate({ kind: "app", fn: 42, arg: { kind: "var", name: "x" } })
    expect is_text(bad_app) to be yes
    set missing_exponent to rean.translate({ kind: "pow", base: { kind: "var", name: "x" }, exponent: { kind: "var" } })
    expect is_text(missing_exponent) to be yes

    expect rean.translate_theorem(42) to be "Theorem: unavailable"
    expect rean.explain_proof(42) to be "Proof Walkthrough: unavailable"
    expect rean.audit(42).sound to be no

    set deep to { kind: "var", name: "x" }
    set depth_i to 0
    while depth_i < 210
        set deep to { kind: "not", operand: deep }
        set depth_i to depth_i + 1
    end
    expect rean.validate_ast(deep).valid to be yes
    expect contains(rean.translate(deep), "maximum AST depth exceeded") to be no
end

test "legendre formula proof and AST budgets are bounded"
    import Rean as rean

    set steps to []
    set step_i to 0
    while step_i < 2049
        set steps to push(steps, { kind: "tactic_step", tactic: "rfl", explanation: "reflexivity" })
        set step_i to step_i + 1
    end
    set big_thm to { kind: "theorem", name: "big_legendre", statement: { kind: "var", name: "x" }, proof_steps: steps }
    set big_audit to rean.audit(big_thm)
    expect big_audit.sound to be no
    expect contains(big_audit.reason, "maximum step count") to be yes
    set big_walk to rean.explain_proof(big_thm)
    expect contains(big_walk, "truncated") to be yes
    expect length(big_walk) < 1048576 to be yes

    set deep_node to { kind: "not", operand: { kind: "var", name: "x" } }
    set deep_i to 0
    while deep_i < 260
        set deep_node to { kind: "not", operand: deep_node }
        set deep_i to deep_i + 1
    end
    set deep_check to rean.validate_ast(deep_node)
    expect deep_check.valid to be no
    expect contains(deep_check.error, "maximum depth") to be yes
end

test "legendre formula deserialization rejects non-AST JSON and remains total"
    import Rean as rean

    set json_number to rean.deserialize_ast("42")
    expect json_number.ok to be no
    expect json_number.kind to be "error"

    set json_list to rean.deserialize_ast("[]")
    expect json_list.ok to be no
    expect json_list.kind to be "error"

    set json_null to rean.deserialize_ast("null")
    expect json_null.ok to be no
    expect json_null.kind to be "error"

    set json_object to rean.deserialize_ast("{\"foo\":1}")
    expect json_object.ok to be no
    expect json_object.kind to be "error"

    set json_bad_kind to rean.deserialize_ast("{\"kind\":\"bogus\"}")
    expect json_bad_kind.ok to be no

    set json_good to rean.deserialize_ast("{\"kind\":\"var\",\"name\":\"x\"}")
    expect json_good.kind to be "var"
    expect json_good.name to be "x"

    set json_unicode to rean.deserialize_ast("{\"kind\":\"var\",\"name\":\"héllo\"}")
    expect json_unicode.kind to be "var"
    expect json_unicode.name to be "héllo"
end

test "legendre formula validator bounds text fields and argument counts"
    import Rean as rean

    set long_text to ""
    set i to 0
    while i < 5000
        set long_text to long_text + "a"
        set i to i + 1
    end

    set long_name to rean.validate_ast({ kind: "var", name: long_text })
    expect long_name.valid to be no
    expect contains(long_name.error, "maximum length") to be yes

    set long_arg to rean.validate_ast({ kind: "predicate", name: "P", args: [long_text] })
    expect long_arg.valid to be no
    expect contains(long_arg.error, "maximum length") to be yes

    set many_args to []
    set j to 0
    while j < 10001
        set many_args to push(many_args, "x")
        set j to j + 1
    end
    set too_many_args to rean.validate_ast({ kind: "predicate", name: "P", args: many_args })
    expect too_many_args.valid to be no
    expect contains(too_many_args.error, "maximum node count") to be yes
end
