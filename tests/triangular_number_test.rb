// Tests for the Gauss Sum Formula for Triangular Numbers component

test "triangular number theorem mirrors the Lean bounded-sum identity"
    import TriangularNumber as tri

    set thm to tri.get_theorem()
    expect thm.name to be "triangular_number"
    expect thm.params[0] to be "n : Nat"

    set n_forall to thm.statement
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set identity to n_forall.body
    expect identity.kind to be "equals"

    set doubled_sum to identity.left
    expect doubled_sum.kind to be "mul"
    expect doubled_sum.left.kind to be "const"
    expect doubled_sum.left.name to be "2"

    set sum_expr to doubled_sum.right
    expect sum_expr.kind to be "sum_range"
    expect sum_expr.binder to be "i"
    expect sum_expr.domain.kind to be "const"
    expect sum_expr.domain.name to be "range n"
    expect sum_expr.body.kind to be "var"
    expect sum_expr.body.name to be "i + 1"

    set product to identity.right
    expect product.kind to be "var"
    expect product.name to be "n * (n + 1)"
end

test "triangular number division form mirrors the Lean quotient statement"
    import TriangularNumber as tri

    set thm to tri.get_division_theorem()
    expect thm.name to be "triangular_number_div"
    expect thm.params[0] to be "n : Nat"

    set statement to thm.statement
    expect statement.kind to be "forall"
    expect statement.body.kind to be "equals"
    expect statement.body.left.kind to be "sum_range"
    expect statement.body.left.binder to be "i"
    expect statement.body.left.domain.name to be "range n"
    expect statement.body.left.body.name to be "i + 1"
    expect statement.body.right.kind to be "floor_div"
    expect statement.body.right.numerator.kind to be "var"
    expect statement.body.right.numerator.name to be "n * (n + 1)"
    expect statement.body.right.denominator.kind to be "const"
    expect statement.body.right.denominator.name to be "2"
end

test "triangular number theorem translates to plain english"
    import Rean as rean
    import TriangularNumber as tri

    set thm to tri.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'triangular_number': for every natural number n, 2 multiplied by the sum over i in range n of i + 1 is equal to n * (n + 1) holds"
end

test "triangular number theorem passes the structural soundness audit"
    import Rean as rean
    import TriangularNumber as tri

    set report to rean.audit(tri.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "triangular_number") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no
end

test "triangular number proof walkthrough follows the Lean induction"
    import Rean as rean
    import TriangularNumber as tri

    set walk to rean.explain_proof(tri.get_theorem())

    expect contains(walk, "induction n with") to be yes
    expect contains(walk, "triSum_succ") to be yes
    expect contains(walk, "Nat.sum_range_succ") to be yes
    expect contains(walk, "Nat.mul_add") to be yes
    expect contains(walk, "triangular_succ_identity") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "triangular number statement survives a JSON AST roundtrip"
    import Rean as rean
    import TriangularNumber as tri

    set statement to tri.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.kind to be "equals"
    expect restored.body.left.kind to be "mul"
    expect restored.body.left.right.kind to be "sum_range"
    expect restored.body.left.right.binder to be "i"
    expect restored.body.left.right.domain.name to be "range n"
    expect restored.body.left.right.body.name to be "i + 1"
    expect restored.body.right.name to be "n * (n + 1)"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "triangular number module exposes its own roundtrip verification"
    import TriangularNumber as tri

    set report to tri.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "n"
    expect contains(report.text, "\"triangular_number\"") to be no
    expect contains(report.text, "\"sum_range\"") to be yes

    set division_report to tri.verify_division_roundtrip()
    expect division_report.ok to be yes
    expect division_report.ast.body.right.kind to be "floor_div"
end

test "triangular number module roundtrip rejects nil, primitives, malformed, unsafe, and oversized inputs"
    import TriangularNumber as tri

    set nil_report to tri._roundtrip(nothing)
    expect nil_report.ok to be no
    expect contains(nil_report.reason, "empty") to be yes

    expect tri._roundtrip(5).ok to be no
    expect tri._roundtrip("range n").ok to be no
    expect tri._roundtrip([]).ok to be no

    set missing_body to tri._roundtrip({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" } })
    expect missing_body.ok to be no
    expect contains(missing_body.reason, "validation") to be yes

    set unsafe_domain to tri._roundtrip({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "i" } })
    expect unsafe_domain.ok to be no
    expect contains(unsafe_domain.reason, "domain") to be yes

    set unknown_kind to tri._roundtrip({ kind: "bogus" })
    expect unknown_kind.ok to be no

    set oversized_name to ""
    set oversized_i to 0
    while oversized_i < 5000
        set oversized_name to oversized_name + "x"
        set oversized_i to oversized_i + 1
    end
    set oversized to tri._roundtrip({ kind: "var", name: oversized_name })
    expect oversized.ok to be no
    expect contains(oversized.reason, "maximum length") to be yes

    expect tri.verify_roundtrip().ok to be yes
    expect tri.verify_division_roundtrip().ok to be yes
end

test "triangular number audit rejects trust escapes, unicode evasion, and binder type drift"
    import Rean as rean
    import TriangularNumber as tri

    set thm to tri.get_theorem()

    set escapes to ["sorry", "admit", "sorryAx", "native_decide", "ofReduceBool", "implemented_by", "axiom", "constant", "opaque", "unsafe", "extern"]
    set escape_index to 0
    while escape_index < length(escapes)
        set escaped_thm to { kind: "theorem", name: "triangular_number", params: thm.params, statement: thm.statement, proof_steps: [ { kind: "tactic_step", tactic: escapes[escape_index], explanation: "pretend" } ] }
        set escape_report to rean.audit(escaped_thm)
        expect escape_report.sound to be no
        expect contains(escape_report.reason, "forbidden trust escape") to be yes
        set escape_index to escape_index + 1
    end

    set unicode_sorry to { kind: "theorem", name: "triangular_number", params: thm.params, statement: thm.statement, proof_steps: [ { kind: "tactic_step", tactic: "sorr\u200By", explanation: "pretend" } ] }
    set unicode_report to rean.audit(unicode_sorry)
    expect unicode_report.sound to be no
    expect contains(unicode_report.reason, "forbidden trust escape") to be yes

    set drifted_statement to { kind: "forall", param: "n", type: "Bool", body: { kind: "equals", left: { kind: "var", name: "n" }, right: { kind: "var", name: "n" } } }
    set drifted_thm to { kind: "theorem", name: "triangular_number", params: ["n : Nat"], statement: drifted_statement, proof_steps: [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix n." } ] }
    set drift_report to rean.audit(drifted_thm)
    expect drift_report.sound to be no
    expect contains(drift_report.reason, "type") to be yes

    set arrow_statement to { kind: "forall", param: "f", type: "Function Nat Bool", body: { kind: "var", name: "f" } }
    set arrow_thm to { kind: "theorem", name: "triangular_arrow_equiv", params: ["f : Nat -> Bool"], statement: arrow_statement, proof_steps: [ { kind: "tactic_step", tactic: "intro f", explanation: "Fix f." } ] }
    expect rean.audit(arrow_thm).sound to be yes
end

test "triangular number validator hardens divisor_sum domains and identifier policy"
    import Rean as rean

    set safe_app to rean.validate_ast({ kind: "divisor_sum", binder: "d", domain: { kind: "app", fn: { kind: "const", name: "Nat.divisors" }, arg: { kind: "var", name: "n" } }, body: { kind: "var", name: "d" } })
    expect safe_app.valid to be yes

    set unsafe_path to rean.validate_ast({ kind: "divisor_sum", binder: "d", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "d" } })
    expect unsafe_path.valid to be no
    expect contains(unsafe_path.error, "domain") to be yes

    set unsafe_fn to rean.validate_ast({ kind: "divisor_sum", binder: "d", domain: { kind: "app", fn: { kind: "const", name: "../../etc/passwd" }, arg: { kind: "var", name: "d" } }, body: { kind: "var", name: "d" } })
    expect unsafe_fn.valid to be no

    set unsafe_arg to rean.validate_ast({ kind: "divisor_sum", binder: "d", domain: { kind: "app", fn: { kind: "const", name: "Nat.divisors" }, arg: { kind: "var", name: "../escape" } }, body: { kind: "var", name: "d" } })
    expect unsafe_arg.valid to be no

    set leading_dot to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: ".hidden" }, body: { kind: "var", name: "i" } })
    expect leading_dot.valid to be no

    set quoted to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "\"hidden\"" }, body: { kind: "var", name: "i" } })
    expect quoted.valid to be no

    set trailing_dot to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "n." }, body: { kind: "var", name: "i" } })
    expect trailing_dot.valid to be no

    set safe_var to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "n" }, body: { kind: "var", name: "i" } })
    expect safe_var.valid to be yes
end

test "triangular number display bounds oversized names and neutralizes html tags"
    import Rean as rean
    import TriangularNumber as tri

    set huge_name to ""
    set huge_i to 0
    while huge_i < 5000
        set huge_name to huge_name + "x"
        set huge_i to huge_i + 1
    end
    set huge_thm to { kind: "theorem", name: huge_name, params: tri.get_theorem().params, statement: tri.get_theorem().statement, proof_steps: tri.get_theorem().proof_steps }
    set huge_translation to rean.translate_theorem(huge_thm)
    expect contains(huge_translation, "<oversized theorem name>") to be yes
    expect length(huge_translation) < 2000 to be yes
    set huge_walk to rean.explain_proof(huge_thm)
    expect contains(huge_walk, "<oversized theorem name>") to be yes

    set html_thm to { kind: "theorem", name: "triangular_number", params: tri.get_theorem().params, statement: tri.get_theorem().statement, proof_steps: [ { kind: "tactic_step", tactic: "exact <script>alert(1)</script>", explanation: "<img src=x onerror=alert(1)>" }, { kind: "tactic_step", tactic: "have h : 0 < n", explanation: "Keep the ordinary comparison readable." } ] }
    set html_walk to rean.explain_proof(html_thm)
    expect contains(html_walk, "<script") to be no
    expect contains(html_walk, "<img") to be no
    expect contains(html_walk, "0 < n") to be yes
end

test "triangular number validator rejects malformed sum and division nodes"
    import Rean as rean

    set missing_binder to rean.validate_ast({ kind: "sum_range", binder: "", domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "i + 1" } })
    expect missing_binder.valid to be no
    expect contains(missing_binder.error, "sum_range") to be yes

    set missing_body to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" } })
    expect missing_body.valid to be no

    set missing_mul_operand to rean.validate_ast({ kind: "mul", left: { kind: "const", name: "2" } })
    expect missing_mul_operand.valid to be no
    expect contains(missing_mul_operand.error, "mul") to be yes

    set missing_denominator to rean.validate_ast({ kind: "floor_div", numerator: { kind: "var", name: "n * (n + 1)" } })
    expect missing_denominator.valid to be no
    expect contains(missing_denominator.error, "floor_div") to be yes
end

test "triangular number Lean source is proof-complete and covers edge cases"
    set lean_src to files_read("lean/triangular_number.lean")

    expect contains(lean_src, "theorem triangular_number") to be yes
    expect contains(lean_src, "theorem triangular_number_div") to be yes
    expect contains(lean_src, "theorem triangular_number_list") to be yes
    expect contains(lean_src, "theorem triangular_number_forall") to be yes
    expect contains(lean_src, "theorem triSum_succ") to be yes
    expect contains(lean_src, "theorem triangular_succ_identity") to be yes
    expect contains(lean_src, "Nat.sum_range_succ") to be yes
    expect contains(lean_src, "#print axioms triangular_number") to be yes
    expect contains(lean_src, "#print axioms triangular_number_forall") to be yes
    expect contains(lean_src, "import Lean.Elab.Command") to be yes
    expect contains(lean_src, "Lean.collectAxioms") to be yes
    expect contains(lean_src, "unexpected axioms") to be yes
    expect contains(lean_src, "``TriangularNumber.triangular_number") to be yes
    expect contains(lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
    expect contains(lean_src, "triSum 0 = 0") to be yes
    expect contains(lean_src, "triSum 5 = 15") to be yes
    expect contains(lean_src, "triSum 10 = 55") to be yes
    expect contains(lean_src, "triSum 5 ≠ 14") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
    expect contains(lean_src, "sorryAx") to be no
    expect contains(lean_src, "native_decide") to be no
    expect contains(lean_src, "implemented_by") to be no
    expect contains(lean_src, "ofReduceBool") to be no
    expect contains(lean_src, "axiom ") to be no
    expect contains(lean_src, "constant ") to be no
    expect contains(lean_src, "opaque ") to be no
    expect contains(lean_src, "unsafe ") to be no
    expect contains(lean_src, "extern ") to be no
end
