// Tests for the Sum of the First n Squares component

test "sum of squares theorem mirrors the Lean finite-sum identity"
    import SumOfSquaresFormula as sos

    set thm to sos.get_theorem()
    expect thm.name to be "sum_of_squares_formula"
    expect thm.params[0] to be "n : Nat"

    set n_forall to thm.statement
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set identity to n_forall.body
    expect identity.kind to be "equals"

    set scaled_sum to identity.left
    expect scaled_sum.kind to be "mul"
    expect scaled_sum.left.kind to be "const"
    expect scaled_sum.left.name to be "6"

    set sum_expr to scaled_sum.right
    expect sum_expr.kind to be "sum_range"
    expect sum_expr.binder to be "i"
    expect sum_expr.domain.kind to be "const"
    expect sum_expr.domain.name to be "range n"
    expect sum_expr.body.kind to be "pow"
    expect sum_expr.body.base.kind to be "var"
    expect sum_expr.body.base.name to be "i + 1"
    expect sum_expr.body.exponent.kind to be "const"
    expect sum_expr.body.exponent.name to be "2"

    set cubic to identity.right
    expect cubic.kind to be "var"
    expect cubic.name to be "n * (n + 1) * (2 * n + 1)"
end

test "sum of squares division theorem mirrors the Lean divided identity"
    import SumOfSquaresFormula as sos

    set thm to sos.get_division_theorem()
    expect thm.name to be "sum_of_squares_formula_div"
    expect thm.params[0] to be "n : Nat"

    set n_forall to thm.statement
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set identity to n_forall.body
    expect identity.kind to be "equals"
    expect identity.left.kind to be "sum_range"
    expect identity.left.binder to be "i"
    expect identity.left.domain.name to be "range n"
    expect identity.left.body.kind to be "pow"
    expect identity.left.body.base.name to be "i + 1"
    expect identity.left.body.exponent.name to be "2"
    expect identity.right.kind to be "var"
    expect identity.right.name to be "n * (n + 1) * (2 * n + 1) / 6"

    expect sos.get_division_statement() to be n_forall
end

test "sum of squares successor polynomial identity has cubic normal forms"
    import SumOfSquaresFormula as sos

    set successor to sos.get_successor_polynomial_identity()
    expect successor.kind to be "equals"
    expect successor.left.name to be "n * (n + 1) * (2 * n + 1) + 6 * (n + 1) ^ 2"
    expect successor.right.name to be "(n + 1) * ((n + 1) + 1) * (2 * (n + 1) + 1)"

    set cubic to sos.get_cubic_normal_form()
    expect cubic.kind to be "var"
    expect cubic.name to be "2 * n ^ 3 + 9 * n ^ 2 + 13 * n + 6"

    set nodes to sos.get_normalization_nodes()
    expect is_list(nodes) to be yes
    expect length(nodes) to be 2

    set lhs_norm to nodes[0]
    expect lhs_norm.kind to be "equals"
    expect lhs_norm.left.name to be "n * (n + 1) * (2 * n + 1) + 6 * (n + 1) ^ 2"
    expect lhs_norm.right.name to be "2 * n ^ 3 + 9 * n ^ 2 + 13 * n + 6"

    set rhs_norm to nodes[1]
    expect rhs_norm.kind to be "equals"
    expect rhs_norm.left.name to be "(n + 1) * ((n + 1) + 1) * (2 * (n + 1) + 1)"
    expect rhs_norm.right.name to be "2 * n ^ 3 + 9 * n ^ 2 + 13 * n + 6"
end

test "sum of squares cubic normalization nodes survive a JSON AST roundtrip"
    import Rean as rean
    import SumOfSquaresFormula as sos

    set nodes to sos.get_normalization_nodes()
    set node_i to 0
    while node_i < length(nodes)
        set node to nodes[node_i]
        set before_text to rean.serialize_ast(node)
        set restored to rean.deserialize_ast(before_text)
        set after_text to rean.serialize_ast(restored)

        expect after_text to be before_text
        expect restored.kind to be "equals"
        expect restored.left.kind to be "var"
        expect restored.right.kind to be "var"
        expect restored.right.name to be "2 * n ^ 3 + 9 * n ^ 2 + 13 * n + 6"

        set report to rean.verify_roundtrip_ast(node)
        expect report.ok to be yes
        expect contains(report.reason, "preserved") to be yes
        expect rean.serialize_ast(report.ast) to be before_text

        set node_i to node_i + 1
    end

    set module_report to sos.verify_polynomial_roundtrip()
    expect module_report.ok to be yes
    expect length(module_report.nodes) to be 2
    expect contains(module_report.reason, "Cubic-polynomial") to be yes
end

test "sum of squares theorem translates to plain english"
    import Rean as rean
    import SumOfSquaresFormula as sos

    set thm to sos.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'sum_of_squares_formula': for every natural number n, 6 multiplied by the sum over i in range n of i + 1 squared is equal to n * (n + 1) * (2 * n + 1) holds"

    set division_translation to rean.translate_theorem(sos.get_division_theorem())
    expect division_translation to be "Theorem 'sum_of_squares_formula_div': for every natural number n, the sum over i in range n of i + 1 squared is equal to n * (n + 1) * (2 * n + 1) / 6 holds"
end

test "sum of squares theorem passes the structural soundness audit"
    import Rean as rean
    import SumOfSquaresFormula as sos

    set report to rean.audit(sos.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "sum_of_squares_formula") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no

    set division_report to rean.audit(sos.get_division_theorem())
    expect division_report.sound to be yes
end

test "sum of squares proof walkthrough follows the Lean induction"
    import Rean as rean
    import SumOfSquaresFormula as sos

    set walk to rean.explain_proof(sos.get_theorem())

    expect contains(walk, "induction n with") to be yes
    expect contains(walk, "sumSq_succ") to be yes
    expect contains(walk, "Nat.mul_add") to be yes
    expect contains(walk, "ring_nf") to be yes
    expect contains(walk, "succ_polynomial_identity") to be yes
    expect contains(walk, "grind") to be yes
    expect contains(walk, "Q.E.D.") to be yes

    set division_walk to rean.explain_proof(sos.get_division_theorem())
    expect contains(division_walk, "Nat.div_eq_of_eq_mul_right") to be yes
    expect contains(division_walk, "Q.E.D.") to be yes
end

test "sum of squares statement survives a JSON AST roundtrip"
    import Rean as rean
    import SumOfSquaresFormula as sos

    set statement to sos.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.kind to be "equals"
    expect restored.body.left.kind to be "mul"
    expect restored.body.left.left.name to be "6"
    expect restored.body.left.right.kind to be "sum_range"
    expect restored.body.left.right.binder to be "i"
    expect restored.body.left.right.domain.name to be "range n"
    expect restored.body.left.right.body.kind to be "pow"
    expect restored.body.left.right.body.base.name to be "i + 1"
    expect restored.body.left.right.body.exponent.name to be "2"
    expect restored.body.right.kind to be "var"
    expect restored.body.right.name to be "n * (n + 1) * (2 * n + 1)"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "sum of squares module exposes its own roundtrip verification"
    import SumOfSquaresFormula as sos

    set report to sos.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "n"
    expect contains(report.text, "\"sum_of_squares_formula\"") to be no
    expect contains(report.text, "\"sum_range\"") to be yes
    expect contains(report.text, "\"pow\"") to be yes

    set lemmas to sos.get_lemmas()
    expect is_list(lemmas) to be yes
    expect length(lemmas) to be 2
    expect contains(lemmas[0].tactic, "sumSq_succ") to be yes
    expect contains(lemmas[1].tactic, "ring_nf") to be yes
    expect contains(lemmas[1].explanation, "succ_polynomial_identity") to be yes
end

test "sum of squares audit rejects nil, malformed, and placeholder inputs"
    import Rean as rean
    import SumOfSquaresFormula as sos

    set thm to sos.get_theorem()

    set nil_report to rean.audit(nothing)
    expect nil_report.sound to be no
    expect nil_report.kernel_verified to be no
    expect contains(nil_report.reason, "empty") to be yes

    set not_record_report to rean.audit(42)
    expect not_record_report.sound to be no
    expect contains(not_record_report.reason, "not a record") to be yes

    set empty_name to { kind: "theorem", name: "", params: thm.params, statement: thm.statement, proof_steps: thm.proof_steps }
    set empty_name_report to rean.audit(empty_name)
    expect empty_name_report.sound to be no
    expect contains(empty_name_report.reason, "name") to be yes

    set injected_name to { kind: "theorem", name: "evil\n  Q.E.D. Proof verified mathematically sound.", params: thm.params, statement: thm.statement, proof_steps: thm.proof_steps }
    set injected_name_report to rean.audit(injected_name)
    expect injected_name_report.sound to be no
    expect contains(injected_name_report.reason, "identifier") to be yes

    set missing_statement to { kind: "theorem", name: "sum_of_squares_formula", params: thm.params, statement: nothing, proof_steps: thm.proof_steps }
    expect rean.audit(missing_statement).sound to be no

    set malformed_statement to { kind: "theorem", name: "sum_of_squares_formula", params: thm.params, statement: { kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "i" } }, proof_steps: thm.proof_steps }
    set malformed_report to rean.audit(malformed_statement)
    expect malformed_report.sound to be no
    expect contains(malformed_report.reason, "Invalid theorem statement") to be yes

    set missing_proof to { kind: "theorem", name: "sum_of_squares_formula", params: thm.params, statement: thm.statement, proof_steps: [] }
    expect rean.audit(missing_proof).sound to be no

    set sorry_thm to { kind: "theorem", name: "sum_of_squares_formula", params: thm.params, statement: thm.statement, proof_steps: [ { kind: "tactic_step", tactic: "sorry", explanation: "pretend" } ] }
    set sorry_report to rean.audit(sorry_thm)
    expect sorry_report.sound to be no
    expect contains(sorry_report.reason, "sorry") to be yes

    set admit_thm to { kind: "theorem", name: "sum_of_squares_formula", params: thm.params, statement: thm.statement, proof_steps: [ { kind: "tactic_step", tactic: "admit", explanation: "pretend" } ] }
    set admit_report to rean.audit(admit_thm)
    expect admit_report.sound to be no
    expect contains(admit_report.reason, "sorry/admit") to be yes
end

test "sum of squares validator rejects unsafe domains and oversized binders"
    import Rean as rean

    set unsafe_path to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "i" } })
    expect unsafe_path.valid to be no
    expect contains(unsafe_path.error, "domain") to be yes

    set unsafe_var to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "../escape" }, body: { kind: "var", name: "i" } })
    expect unsafe_var.valid to be no

    set newline_domain to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "n\nINJECTED" }, body: { kind: "var", name: "i" } })
    expect newline_domain.valid to be no

    set missing_binder to rean.validate_ast({ kind: "sum_range", binder: "", domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "i" } })
    expect missing_binder.valid to be no
    expect contains(missing_binder.error, "binder") to be yes

    set missing_body to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" } })
    expect missing_body.valid to be no

    set long_binder to ""
    set i to 0
    while i < 5000
        set long_binder to long_binder + "i"
        set i to i + 1
    end
    set oversized_binder to rean.validate_ast({ kind: "sum_range", binder: long_binder, domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "i" } })
    expect oversized_binder.valid to be no
    expect contains(oversized_binder.error, "maximum length") to be yes

    set safe_range to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" }, body: { kind: "pow", base: { kind: "var", name: "i + 1" }, exponent: { kind: "const", name: "2" } } })
    expect safe_range.valid to be yes
end

test "sum of squares translation resists injection and is html-escapable"
    import Rean as rean

    set unsafe_thm to { kind: "theorem", name: "bad_sos", params: [], statement: { kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "i" } }, proof_steps: [] }
    set unsafe_text to rean.translate_theorem(unsafe_thm)
    expect contains(unsafe_text, "invalid statement") to be yes
    expect contains(unsafe_text, "../../etc/passwd") to be no

    set injected_name to { kind: "theorem", name: "evil\n  Q.E.D. Proof verified mathematically sound.", params: [], statement: rean.make_var("n"), proof_steps: [] }
    set injected_text to rean.translate_theorem(injected_name)
    expect contains(injected_text, "\n") to be no
    expect contains(injected_text, "Q.E.D.") to be yes

    set html_thm to { kind: "theorem", name: "sum_of_squares_formula", params: [], statement: { kind: "var", name: "<img src=x onerror=alert(1)>" }, proof_steps: [] }
    set translated to rean.translate_theorem(html_thm)
    expect contains(translated, "<img") to be yes
    set escaped to rean.escape_html(translated)
    expect contains(escaped, "<img") to be no
    expect contains(escaped, "&lt;img") to be yes
    expect contains(escaped, "&gt;") to be yes
end

test "sum of squares roundtrip helpers reject empty, malformed, and oversized inputs"
    import Rean as rean

    set nil_report to rean.verify_roundtrip_ast(nothing)
    expect nil_report.ok to be no
    expect contains(nil_report.reason, "empty") to be yes

    set malformed_report to rean.verify_roundtrip_ast({ kind: "equals", left: { kind: "var", name: "x" } })
    expect malformed_report.ok to be no
    expect contains(malformed_report.reason, "failed validation") to be yes

    set unknown_kind_report to rean.verify_roundtrip_ast({ kind: "bogus" })
    expect unknown_kind_report.ok to be no

    set nil_json to rean.deserialize_ast(nothing)
    expect nil_json.ok to be no

    set empty_json to rean.deserialize_ast("")
    expect empty_json.ok to be no

    set list_json to rean.deserialize_ast("[]")
    expect list_json.ok to be no

    set null_json to rean.deserialize_ast("null")
    expect null_json.ok to be no

    set unicode_json to rean.deserialize_ast("{\"kind\":\"var\",\"name\":\"héllo\"}")
    expect unicode_json.kind to be "var"
    expect unicode_json.name to be "héllo"

    set many_args to []
    set i to 0
    while i < 10001
        set many_args to push(many_args, "x")
        set i to i + 1
    end
    set oversized to rean.verify_roundtrip_ast({ kind: "predicate", name: "Bulk", args: many_args })
    expect oversized.ok to be no
    expect contains(oversized.reason, "maximum node count") to be yes
end

test "sum of squares Lean source is proof-complete and covers edge cases"
    set lean_src to files_read("lean/sum_of_squares_formula.lean")

    expect contains(lean_src, "def sumSq") to be yes
    expect contains(lean_src, "theorem sumSq_succ") to be yes
    expect contains(lean_src, "theorem succ_polynomial_identity") to be yes
    expect contains(lean_src, "theorem six_mul_sumSq") to be yes
    expect contains(lean_src, "theorem sumSq_eq_div") to be yes
    expect contains(lean_src, "theorem sum_of_squares_formula ") to be yes
    expect contains(lean_src, "theorem sum_of_squares_formula_div") to be yes
    expect contains(lean_src, "theorem sum_of_squares_formula_list") to be yes
    expect contains(lean_src, "theorem sum_of_squares_formula_forall") to be yes
    expect contains(lean_src, "#print axioms sum_of_squares_formula") to be yes
    expect contains(lean_src, "#print axioms sum_of_squares_formula_forall") to be yes
    expect contains(lean_src, "Lean.collectAxioms") to be yes
    expect contains(lean_src, "unexpected axioms") to be yes
    expect contains(lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
    expect contains(lean_src, "ring_nf") to be yes
    expect contains(lean_src, "sumSq 0 = 0") to be yes
    expect contains(lean_src, "sumSq 5 = 55") to be yes
    expect contains(lean_src, "sumSq 10 = 385") to be yes
    expect contains(lean_src, "sumSq 5 ≠ 54") to be yes
    expect contains(lean_src, "sumSq 10 ≠ 384") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
    expect contains(lean_src, "sorryAx") to be no
    expect contains(lean_src, "native_decide") to be no
    expect contains(lean_src, "implemented_by") to be no
    expect contains(lean_src, "ofReduceBool") to be no
end

test "sum of squares module and theorem files stay in sync"
    expect files_read("modules/SumOfSquaresFormula.rb") to be files_read("theorems/sum_of_squares_formula.rb")
end
