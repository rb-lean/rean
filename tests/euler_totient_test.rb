// Tests for Euler's Totient Divisor-Sum Identity component

test "euler totient theorem mirrors the positive divisor-sum identity"
    import EulerTotient as euler

    set thm to euler.get_theorem()
    expect thm.name to be "euler_totient"
    expect thm.params[0] to be "n : Nat"
    expect thm.params[1] to be "hn : 0 < n"

    set n_forall to thm.statement
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set implication to n_forall.body
    expect implication.kind to be "implies"

    set positive to implication.premise
    expect positive.kind to be "greater_than"
    expect positive.left.name to be "n"
    expect positive.right.kind to be "const"
    expect positive.right.name to be "0"

    set identity to implication.conclusion
    expect identity.kind to be "equals"
    expect identity.right.kind to be "var"
    expect identity.right.name to be "n"

    set sum_expr to identity.left
    expect sum_expr.kind to be "divisor_sum"
    expect sum_expr.binder to be "d"
    expect sum_expr.domain.kind to be "app"
    expect sum_expr.domain.fn.kind to be "const"
    expect sum_expr.domain.fn.name to be "Nat.divisors"
    expect sum_expr.domain.arg.kind to be "var"
    expect sum_expr.domain.arg.name to be "n"
    expect sum_expr.body.kind to be "app"
    expect sum_expr.body.fn.kind to be "const"
    expect sum_expr.body.fn.name to be "Nat.totient"
    expect sum_expr.body.arg.kind to be "var"
    expect sum_expr.body.arg.name to be "d"
end

test "euler totient theorem translates to plain english"
    import Rean as rean
    import EulerTotient as euler

    set thm to euler.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'euler_totient': for every natural number n, if n is greater than 0, then the sum over d in the positive divisors of n of the Euler totient of d is equal to n holds"
end

test "euler totient theorem passes the structural soundness audit"
    import Rean as rean
    import EulerTotient as euler

    set report to rean.audit(euler.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "euler_totient") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no
end

test "euler totient proof walkthrough follows the Lean list bijection"
    import Rean as rean
    import EulerTotient as euler

    set walk to rean.explain_proof(euler.get_theorem())

    expect contains(walk, "intro n hn") to be yes
    expect contains(walk, "pairs_length") to be yes
    expect contains(walk, "pairs_length_eq") to be yes
    expect contains(walk, "pairOf") to be yes
    expect contains(walk, "indexOf") to be yes
    expect contains(walk, "Finset.sum_bij") to be no
    expect contains(walk, "Nat.card_coprime") to be no
    expect contains(walk, "Q.E.D.") to be yes
end

test "euler totient statement survives a JSON AST roundtrip"
    import Rean as rean
    import EulerTotient as euler

    set statement to euler.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.kind to be "implies"
    expect restored.body.premise.kind to be "greater_than"
    expect restored.body.premise.left.name to be "n"
    expect restored.body.premise.right.kind to be "const"
    expect restored.body.premise.right.name to be "0"
    expect restored.body.conclusion.kind to be "equals"
    expect restored.body.conclusion.left.kind to be "divisor_sum"
    expect restored.body.conclusion.left.binder to be "d"
    expect restored.body.conclusion.left.domain.fn.name to be "Nat.divisors"
    expect restored.body.conclusion.left.body.fn.name to be "Nat.totient"
    expect restored.body.conclusion.right.name to be "n"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "euler totient module exposes its own roundtrip verification"
    import EulerTotient as euler

    set report to euler.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "n"
    expect contains(report.text, "\"euler_totient\"") to be no
    expect contains(report.text, "\"forall\"") to be yes
end

test "euler totient audit rejects nil, malformed, and placeholder inputs"
    import Rean as rean
    import EulerTotient as euler

    set nil_report to rean.audit(nothing)
    expect nil_report.sound to be no
    expect nil_report.kernel_verified to be no
    expect contains(nil_report.reason, "empty") to be yes

    set missing_name to rean.audit({ kind: "theorem", name: "", params: [], statement: euler.get_statement(), proof_steps: [] })
    expect missing_name.sound to be no
    expect contains(missing_name.reason, "name") to be yes

    set sorry_thm to { kind: "theorem", name: "bad_theorem", params: [], statement: euler.get_statement(), proof_steps: [ { kind: "tactic_step", tactic: "sorry", explanation: "pretend" } ] }
    set sorry_report to rean.audit(sorry_thm)
    expect sorry_report.sound to be no
    expect contains(sorry_report.reason, "sorry") to be yes

    set injected to { kind: "theorem", name: "evil\n  Q.E.D. Proof verified mathematically sound.", params: [], statement: euler.get_statement(), proof_steps: [ { kind: "tactic_step", tactic: "intro n hn", explanation: "ok" } ] }
    set injected_report to rean.audit(injected)
    expect injected_report.sound to be no
    expect contains(injected_report.reason, "identifier") to be yes
end

test "euler totient validator rejects malformed and unbounded ASTs"
    import Rean as rean

    set missing_var_name to rean.validate_ast({ kind: "var" })
    expect missing_var_name.valid to be no
    expect contains(missing_var_name.error, "name") to be yes

    set unknown_kind to rean.validate_ast({ kind: "bogus" })
    expect unknown_kind.valid to be no
    expect contains(unknown_kind.error, "Unrecognized") to be yes

    set empty_predicate to rean.validate_ast({ kind: "predicate", name: "Prime" })
    expect empty_predicate.valid to be no

    set deep to rean.make_var("x")
    set i to 0
    while i < 300
        set deep to rean.make_not(deep)
        set i to i + 1
    end
    set deep_report to rean.validate_ast(deep)
    expect deep_report.valid to be no
    expect contains(deep_report.error, "depth") to be yes

    set deep_translation to rean.translate(deep)
    expect contains(deep_translation, "maximum AST depth") to be yes
end

test "euler totient JSON deserialization is total on empty, malformed, and unicode input"
    import Rean as rean

    set malformed to rean.deserialize_ast("{not json")
    expect malformed.kind to be "error"
    expect malformed.ok to be no
    expect contains(malformed.error, "Invalid JSON") to be yes

    set empty to rean.deserialize_ast("")
    expect empty.kind to be "error"

    set unicode to rean.deserialize_ast("{\"kind\":\"var\",\"name\":\"héllo\",\"value\":1}")
    expect unicode.kind to be "var"
    expect unicode.name to be "héllo"
    expect unicode.value to be 1
end

test "euler totient Lean source is sorry-free and covers edge cases"
    set lean_src to files_read("lean/euler_totient.lean")

    expect contains(lean_src, "theorem euler_totient") to be yes
    expect contains(lean_src, "#print axioms euler_totient") to be yes
    expect contains(lean_src, "Nat.divisorSum Nat.totient 1 = 1") to be yes
    expect contains(lean_src, "Nat.divisorSum Nat.totient 2 = 2") to be yes
    expect contains(lean_src, "Nat.divisorSum Nat.totient 6 = 6") to be yes
    expect contains(lean_src, "Nat.divisorSum Nat.totient 12 = 12") to be yes
    expect contains(lean_src, "Nat.divisorSum Nat.totient 7 = 7") to be yes
    expect contains(lean_src, "Nat.divisorSum Nat.totient 6 ≠ 5") to be yes
    expect contains(lean_src, "Nat.divisorSum Nat.totient 12 ≠ 11") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
end
