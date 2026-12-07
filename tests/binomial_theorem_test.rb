// Tests for the Binomial Expansion Identity theorem component

test "binomial theorem mirrors the real-valued expansion identity"
    import BinomialTheorem as binomial

    set thm to binomial.get_theorem()
    expect thm.name to be "binomial_theorem"
    expect thm.params[0] to be "n : Nat"
    expect thm.params[1] to be "a : Real"
    expect thm.params[2] to be "b : Real"

    set n_forall to thm.statement
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set a_forall to n_forall.body
    expect a_forall.kind to be "forall"
    expect a_forall.param to be "a"
    expect a_forall.type to be "Real"

    set b_forall to a_forall.body
    expect b_forall.kind to be "forall"
    expect b_forall.param to be "b"
    expect b_forall.type to be "Real"

    set identity to b_forall.body
    expect identity.kind to be "equals"
    expect identity.left.name to be "(a + b)^n"
    expect contains(identity.right.name, "Finset.range (n + 1)") to be yes
    expect contains(identity.right.name, "Nat.choose n k") to be yes
    expect contains(identity.right.name, "a^k") to be yes
    expect contains(identity.right.name, "b^(n - k)") to be yes
end

test "binomial theorem translates to plain english"
    import Rean as rean
    import BinomialTheorem as binomial

    set thm to binomial.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'binomial_theorem': for every natural number n, for every real number a, for every real number b, (a + b)^n is equal to sum over k in Finset.range (n + 1) of Nat.choose n k * a^k * b^(n - k) holds"
end

test "binomial theorem passes the soundness audit"
    import Rean as rean
    import BinomialTheorem as binomial

    set report to rean.audit(binomial.get_theorem())

    expect report.sound to be yes
    expect contains(report.reason, "binomial_theorem") to be yes
    expect report.kernel_verified to be no
    expect contains(report.reason, "structural") to be yes
end

test "binomial proof walkthrough follows the inductive expansion"
    import Rean as rean
    import BinomialTheorem as binomial

    set walk to rean.explain_proof(binomial.get_theorem())

    expect contains(walk, "induction n with") to be yes
    expect contains(walk, "Finset.sum_range_succ") to be yes
    expect contains(walk, "Nat.choose_succ_succ") to be yes
    expect contains(walk, "ring_nf") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "binomial statement survives a JSON AST roundtrip"
    import Rean as rean
    import BinomialTheorem as binomial

    set statement to binomial.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.body.body.right.name to be "sum over k in Finset.range (n + 1) of Nat.choose n k * a^k * b^(n - k)"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "binomial module exposes its own roundtrip verification"
    import BinomialTheorem as binomial

    set report to binomial.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "n"
    expect contains(report.text, "\"binomial_theorem\"") to be no
    expect contains(report.text, "\"forall\"") to be yes
end
