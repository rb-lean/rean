// Tests for the Cauchy-Schwarz Inequality theorem component

test "cauchy schwarz theorem mirrors the finite-sum inequality"
    import CauchySchwarz as cauchy

    set thm to cauchy.get_theorem()
    expect thm.name to be "cauchy_schwarz"
    expect thm.params[0] to be "n : Nat"
    expect thm.params[1] to be "a : Fin n -> Real"
    expect thm.params[2] to be "b : Fin n -> Real"

    set n_forall to thm.statement
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set a_forall to n_forall.body
    expect a_forall.kind to be "forall"
    expect a_forall.param to be "a"
    expect a_forall.type to be "Function (Fin n) Real"

    set b_forall to a_forall.body
    expect b_forall.kind to be "forall"
    expect b_forall.param to be "b"
    expect b_forall.type to be "Function (Fin n) Real"

    set inequality to b_forall.body
    expect inequality.kind to be "less_than_or_equal"
    expect inequality.left.kind to be "var"
    expect inequality.left.name to be "(sum over i in Fin n of a i * b i)^2"
    expect inequality.right.kind to be "var"
    expect inequality.right.name to be "(sum over i in Fin n of a i^2) * (sum over i in Fin n of b i^2)"
end

test "cauchy schwarz theorem translates to plain english"
    import Rean as rean
    import CauchySchwarz as cauchy

    set thm to cauchy.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'cauchy_schwarz': for every natural number n, for every real-valued sequence of length n a, for every real-valued sequence of length n b, (sum over i in Fin n of a i * b i)^2 is less than or equal to (sum over i in Fin n of a i^2) * (sum over i in Fin n of b i^2) holds"
end

test "cauchy schwarz theorem passes the soundness audit"
    import Rean as rean
    import CauchySchwarz as cauchy

    set report to rean.audit(cauchy.get_theorem())

    expect report.sound to be yes
    expect contains(report.reason, "cauchy_schwarz") to be yes
    expect report.kernel_verified to be no
    expect contains(report.reason, "structural") to be yes
end

test "cauchy schwarz proof walkthrough follows the finite-sum lemma"
    import Rean as rean
    import CauchySchwarz as cauchy

    set walk to rean.explain_proof(cauchy.get_theorem())

    expect contains(walk, "intro n a b") to be yes
    expect contains(walk, "Finset.sum_mul_sq_le_sq_mul_sq") to be yes
    expect contains(walk, "simpa using hCS") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "cauchy schwarz statement survives a JSON AST roundtrip"
    import Rean as rean
    import CauchySchwarz as cauchy

    set statement to cauchy.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.body.body.kind to be "less_than_or_equal"
    expect restored.body.body.body.right.name to be "(sum over i in Fin n of a i^2) * (sum over i in Fin n of b i^2)"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "cauchy schwarz module exposes its own roundtrip verification"
    import CauchySchwarz as cauchy

    set report to cauchy.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "n"
    expect contains(report.text, "\"cauchy_schwarz\"") to be no
    expect contains(report.text, "\"forall\"") to be yes
end
