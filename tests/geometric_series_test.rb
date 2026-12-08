// Tests for the Finite Geometric Series Formula component

test "geometric series theorem mirrors the Lean commutative-ring identity"
    import GeometricSeries as geometric

    set thm to geometric.get_theorem()
    expect thm.name to be "geometric_series"
    expect thm.params[0] to be "q : R"
    expect thm.params[1] to be "n : Nat"

    set q_forall to thm.statement
    expect q_forall.kind to be "forall"
    expect q_forall.param to be "q"
    expect q_forall.type to be "R"

    set n_forall to q_forall.body
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set identity to n_forall.body
    expect identity.kind to be "equals"
    expect identity.left.kind to be "mul"
    expect identity.left.left.kind to be "var"
    expect identity.left.left.name to be "q - 1"
    expect identity.left.right.kind to be "sum_range"
    expect identity.left.right.binder to be "i"
    expect identity.left.right.domain.name to be "range n"
    expect identity.left.right.body.kind to be "pow"
    expect identity.left.right.body.base.name to be "q"
    expect identity.left.right.body.exponent.name to be "i"
    expect identity.right.kind to be "var"
    expect identity.right.name to be "q^n - 1"
end

test "geometric series exposes a reusable finite range sum and power term"
    import GeometricSeries as geometric

    set sum_expr to geometric.get_geometric_sum()
    expect sum_expr.kind to be "sum_range"
    expect sum_expr.binder to be "i"
    expect sum_expr.domain.kind to be "const"
    expect sum_expr.domain.name to be "range n"
    expect sum_expr.body.kind to be "pow"
    expect sum_expr.body.base.kind to be "var"
    expect sum_expr.body.base.name to be "q"
    expect sum_expr.body.exponent.kind to be "var"
    expect sum_expr.body.exponent.name to be "i"

    set power to geometric.get_power_term()
    expect power.kind to be "pow"
    expect power.base.name to be "q"
    expect power.exponent.name to be "n"
end

test "geometric series exposes reusable finite range sum and power lemmas"
    import GeometricSeries as geometric

    set lemmas to geometric.get_lemmas()
    expect is_list(lemmas) to be yes
    expect length(lemmas) to be 2

    set sum_lemma to geometric.get_sum_range_lemma()
    expect sum_lemma.kind to be "tactic_step"
    expect contains(sum_lemma.tactic, "geomSum_succ") to be yes
    expect contains(sum_lemma.explanation, "geomSum_succ") to be yes

    set pow_lemma to geometric.get_pow_succ_lemma()
    expect pow_lemma.kind to be "tactic_step"
    expect contains(pow_lemma.tactic, "pow_succ_reusable") to be yes
    expect contains(pow_lemma.explanation, "pow_succ_reusable") to be yes
end

test "geometric series ratio theorem carries the q != 1 hypothesis"
    import GeometricSeries as geometric

    set ratio to geometric.get_ratio_theorem()
    expect ratio.name to be "geometric_series_ratio_ne_one"
    expect ratio.params[0] to be "q : F"
    expect ratio.params[1] to be "n : Nat"

    set q_forall to ratio.statement
    expect q_forall.kind to be "forall"
    expect q_forall.param to be "q"
    expect q_forall.type to be "F"
    set n_forall to q_forall.body
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    set guard to n_forall.body
    expect guard.kind to be "implies"
    expect guard.premise.kind to be "not"
    expect guard.premise.operand.left.name to be "q"
    expect guard.premise.operand.right.name to be "1"

    set identity to guard.conclusion
    expect identity.kind to be "equals"
    expect identity.left.kind to be "sum_range"
    expect identity.left.binder to be "i"
    expect identity.left.domain.name to be "range n"
    expect identity.left.body.kind to be "pow"
    expect identity.left.body.base.name to be "q"
    expect identity.left.body.exponent.name to be "i"
    expect identity.right.kind to be "var"
    expect identity.right.name to be "(q^n - 1) / (q - 1)"
end

test "geometric series theorem translates to plain english"
    import Rean as rean
    import GeometricSeries as geometric

    set thm to geometric.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'geometric_series': for every commutative ring element q, for every natural number n, q - 1 multiplied by the sum over i in range n of q raised to the power i is equal to q^n - 1 holds"
end

test "geometric series ratio translates to plain english"
    import Rean as rean
    import GeometricSeries as geometric

    set ratio to geometric.get_ratio_theorem()
    set translation to rean.translate_theorem(ratio)

    expect contains(translation, "geometric_series_ratio_ne_one") to be yes
    expect contains(translation, "for every field element q") to be yes
    expect contains(translation, "it is not the case that q is equal to 1") to be yes
    expect contains(translation, "the sum over i in range n of q raised to the power i") to be yes
    expect contains(translation, "(q^n - 1) / (q - 1)") to be yes
end

test "geometric series theorem passes the structural soundness audit"
    import Rean as rean
    import GeometricSeries as geometric

    set thm to geometric.get_theorem()
    set report to rean.audit(thm)

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "geometric_series") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no
    expect rean.validate_ast(thm.statement).valid to be yes
    expect thm.statement.body.body.left.kind to be "mul"
    expect thm.statement.body.body.left.right.kind to be "sum_range"
end

test "geometric series proof walkthrough follows the Lean telescoping induction"
    import Rean as rean
    import GeometricSeries as geometric

    set walk to rean.explain_proof(geometric.get_theorem())

    expect contains(walk, "intro q n") to be yes
    expect contains(walk, "induction n with") to be yes
    expect contains(walk, "rw [geomSum, CR.mul_add, ih, sub_one_mul_pow]") to be yes
    expect contains(walk, "sub_one_mul_pow") to be yes
    expect contains(walk, "exact sub_one_add_sub") to be yes
    expect contains(walk, "Q.E.D.") to be yes
    expect contains(walk, "Finset.sum_range_succ") to be no
    expect contains(walk, "Finset.mul_sum") to be no
    expect contains(walk, "[field_simp]") to be no
    expect contains(walk, "[ring]") to be no
end

test "geometric series ratio walkthrough follows the Lean ratio proof"
    import Rean as rean
    import GeometricSeries as geometric

    set walk to rean.explain_proof(geometric.get_ratio_theorem())

    expect contains(walk, "apply geometric_series_ratio q n") to be yes
    expect contains(walk, "sub_add_cancel") to be yes
    expect contains(walk, "Q.E.D.") to be yes
    expect contains(walk, "[field_simp]") to be no
    expect contains(walk, "[ring]") to be no
end

test "geometric series statement survives a JSON AST roundtrip"
    import Rean as rean
    import GeometricSeries as geometric

    set statement to geometric.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.param to be "q"
    expect restored.type to be "R"
    expect restored.body.kind to be "forall"
    expect restored.body.param to be "n"
    expect restored.body.body.kind to be "equals"
    expect restored.body.body.left.kind to be "mul"
    expect restored.body.body.left.left.name to be "q - 1"
    expect restored.body.body.left.right.kind to be "sum_range"
    expect restored.body.body.left.right.body.kind to be "pow"
    expect restored.body.body.right.name to be "q^n - 1"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "geometric series ratio statement survives a JSON AST roundtrip"
    import Rean as rean
    import GeometricSeries as geometric

    set statement to geometric.get_ratio_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)

    expect rean.serialize_ast(restored) to be before_text
    expect restored.type to be "F"
    expect restored.body.type to be "Nat"
    expect restored.body.body.conclusion.left.kind to be "sum_range"
    expect restored.body.body.conclusion.left.body.kind to be "pow"
    expect restored.body.body.conclusion.right.name to be "(q^n - 1) / (q - 1)"
end

test "geometric series module exposes its own roundtrip verification"
    import GeometricSeries as geometric

    set report to geometric.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "q"
    expect report.ast.type to be "R"
    expect contains(report.text, "\"geometric_series\"") to be no
    expect contains(report.text, "\"forall\"") to be yes
end

test "geometric series validator rejects malformed sum and power nodes"
    import Rean as rean

    set missing_binder to rean.validate_ast({ kind: "sum_range", binder: "", domain: { kind: "const", name: "range n" }, body: { kind: "pow", base: { kind: "var", name: "q" }, exponent: { kind: "var", name: "i" } } })
    expect missing_binder.valid to be no
    expect contains(missing_binder.error, "sum_range") to be yes

    set missing_body to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" } })
    expect missing_body.valid to be no

    set missing_base to rean.validate_ast({ kind: "pow", exponent: { kind: "var", name: "n" } })
    expect missing_base.valid to be no
    expect contains(missing_base.error, "pow") to be yes

    set missing_exponent to rean.validate_ast({ kind: "pow", base: { kind: "var", name: "q" } })
    expect missing_exponent.valid to be no
    expect contains(missing_exponent.error, "pow") to be yes
end

test "geometric series validator rejects unsafe sum_range domains"
    import Rean as rean

    set unsafe_path to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "q" } })
    expect unsafe_path.valid to be no
    expect contains(unsafe_path.error, "sum_range") to be yes
    expect contains(unsafe_path.error, "domain") to be yes

    set unsafe_variable to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "../escape" }, body: { kind: "var", name: "q" } })
    expect unsafe_variable.valid to be no

    set equivalent_finset to rean.validate_ast({ kind: "finset_sum", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "q" } })
    expect equivalent_finset.valid to be no

    set safe_range to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "q" } })
    expect safe_range.valid to be yes

    set safe_numeric to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "{0, 1, 2}" }, body: { kind: "var", name: "q" } })
    expect safe_numeric.valid to be yes
end

test "geometric series translation enforces a node budget on shared ASTs"
    import Rean as rean

    set node to { kind: "var", name: "q" }
    set i to 0
    while i < 20
        set node to { kind: "and", left: node, right: node }
        set i to i + 1
    end
    set out to rean.translate(node)
    expect contains(out, "maximum AST node budget exceeded") to be yes
end

test "geometric series translation rejects unsafe statement domains before rendering"
    import Rean as rean

    set bad_thm to { kind: "theorem", name: "bad_geometric", statement: { kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "q" } }, proof_steps: [] }
    set out to rean.translate_theorem(bad_thm)
    expect contains(out, "invalid statement") to be yes
    expect contains(out, "../../etc/passwd") to be no
end

test "geometric series translation text can be escaped for html sinks"
    import Rean as rean

    set escaped to rean.escape_html("<script>alert('x') & y</script>")
    expect contains(escaped, "<script>") to be no
    expect contains(escaped, "&lt;script&gt;") to be yes
    expect contains(escaped, "&amp;") to be yes
    expect contains(escaped, "&#39;") to be yes
end

test "geometric series module and theorem mirrors stay byte-identical"
    set module_src to files_read("modules/GeometricSeries.rb")
    set theorem_src to files_read("theorems/geometric_series.rb")
    expect module_src to be theorem_src
end

test "geometric series Lean source is structurally aligned (kernel checked by external gate)"
    set lean_src to files_read("lean/geometric_series.lean")

    expect contains(lean_src, "class CommRing") to be yes
    expect contains(lean_src, "class Field") to be yes
    expect contains(lean_src, "def geomSum") to be yes
    expect contains(lean_src, "theorem geomSum_succ") to be yes
    expect contains(lean_src, "theorem pow_succ_reusable") to be yes
    expect contains(lean_src, "theorem sub_one_mul_pow") to be yes
    expect contains(lean_src, "theorem geomSum_mul") to be yes
    expect contains(lean_src, "theorem geometric_series") to be yes
    expect contains(lean_src, "theorem geometric_series_ne_one") to be yes
    expect contains(lean_src, "theorem geometric_series_forall") to be yes
    expect contains(lean_src, "theorem geometric_series_ratio") to be yes
    expect contains(lean_src, "theorem geometric_series_ratio_ne_one") to be yes
    expect contains(lean_src, "theorem geometric_series_int") to be yes
    expect contains(lean_src, "theorem geometric_series_rat") to be yes
    expect contains(lean_src, "#print axioms geometric_series") to be yes
    expect contains(lean_src, "rw [geomSum, CR.mul_zero, CR.pow_zero]") to be yes
    expect contains(lean_src, "rw [geomSum, CR.mul_add, ih, sub_one_mul_pow]") to be yes
    expect contains(lean_src, "exact sub_one_add_sub (q ^ n) (q ^ (n + 1))") to be yes
    expect contains(lean_src, "apply eq_div_of_mul_eq hq") to be yes
    expect contains(lean_src, "rw [FR.mul_comm]") to be yes
    expect contains(lean_src, "exact geomSum_mul q n") to be yes
    expect contains(lean_src, "apply geometric_series_ratio q n") to be yes
    expect contains(lean_src, "Lean.collectAxioms") to be yes
    expect contains(lean_src, "unexpected axioms") to be yes
    expect contains(lean_src, "geomSum (2 : Int) 5 = 31") to be yes
    expect contains(lean_src, "geomSum (2 : Int) 3 ≠ 8") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
    expect contains(lean_src, "sorryAx") to be no
    expect contains(lean_src, "native_decide") to be no
    expect contains(lean_src, "implemented_by") to be no
    expect contains(lean_src, "ofReduceBool") to be no
end
