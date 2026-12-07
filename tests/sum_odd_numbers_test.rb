// Tests for the Sum of the First n Odd Numbers component

test "sum odd numbers theorem mirrors the Lean range identity"
    import SumOddNumbers as odd

    set thm to odd.get_theorem()
    expect thm.name to be "sum_odd_numbers"
    expect thm.params[0] to be "n : Nat"

    set n_forall to thm.statement
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set identity to n_forall.body
    expect identity.kind to be "equals"

    set sum_expr to identity.left
    expect sum_expr.kind to be "sum_range"
    expect sum_expr.binder to be "i"
    expect sum_expr.domain.kind to be "const"
    expect sum_expr.domain.name to be "range n"
    expect sum_expr.body.kind to be "var"
    expect sum_expr.body.name to be "2 * i + 1"

    set square to identity.right
    expect square.kind to be "pow"
    expect square.base.kind to be "var"
    expect square.base.name to be "n"
    expect square.exponent.kind to be "const"
    expect square.exponent.name to be "2"
end

test "sum odd numbers theorem translates to plain english"
    import Rean as rean
    import SumOddNumbers as odd

    set thm to odd.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'sum_odd_numbers': for every natural number n, the sum over i in range n of 2 * i + 1 is equal to n squared holds"
end

test "sum odd numbers theorem passes the structural soundness audit"
    import Rean as rean
    import SumOddNumbers as odd

    set report to rean.audit(odd.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "sum_odd_numbers") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no
end

test "sum odd numbers proof walkthrough follows the Lean induction"
    import Rean as rean
    import SumOddNumbers as odd

    set walk to rean.explain_proof(odd.get_theorem())

    expect contains(walk, "induction n with") to be yes
    expect contains(walk, "sumOdd_succ") to be yes
    expect contains(walk, "Nat.pow_two") to be yes
    expect contains(walk, "square_succ") to be yes
    expect contains(walk, "ac_rfl") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "sum odd numbers statement survives a JSON AST roundtrip"
    import Rean as rean
    import SumOddNumbers as odd

    set statement to odd.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.kind to be "equals"
    expect restored.body.left.kind to be "sum_range"
    expect restored.body.left.binder to be "i"
    expect restored.body.left.domain.name to be "range n"
    expect restored.body.left.body.name to be "2 * i + 1"
    expect restored.body.right.kind to be "pow"
    expect restored.body.right.base.name to be "n"
    expect restored.body.right.exponent.name to be "2"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "sum odd numbers module exposes its own roundtrip verification"
    import SumOddNumbers as odd

    set report to odd.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "n"
    expect contains(report.text, "\"sum_odd_numbers\"") to be no
    expect contains(report.text, "\"sum_range\"") to be yes
end

test "sum odd numbers validator rejects malformed sum and power nodes"
    import Rean as rean

    set missing_binder to rean.validate_ast({ kind: "sum_range", binder: "", domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "2 * i + 1" } })
    expect missing_binder.valid to be no
    expect contains(missing_binder.error, "sum_range") to be yes

    set missing_body to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" } })
    expect missing_body.valid to be no

    set missing_exponent to rean.validate_ast({ kind: "pow", base: { kind: "var", name: "n" } })
    expect missing_exponent.valid to be no
    expect contains(missing_exponent.error, "pow") to be yes
end

test "sum odd numbers Lean source is proof-complete and covers edge cases"
    set lean_src to files_read("lean/sum_odd_numbers.lean")

    expect contains(lean_src, "theorem sum_odd_numbers") to be yes
    expect contains(lean_src, "theorem sum_odd_numbers_list") to be yes
    expect contains(lean_src, "theorem sum_odd_numbers_forall") to be yes
    expect contains(lean_src, "theorem sumOdd_succ") to be yes
    expect contains(lean_src, "#print axioms sum_odd_numbers") to be yes
    expect contains(lean_src, "sumOdd 0 = 0") to be yes
    expect contains(lean_src, "sumOdd 5 = 25") to be yes
    expect contains(lean_src, "sumOdd 10 = 100") to be yes
    expect contains(lean_src, "sumOdd 5 ≠ 24") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
end
