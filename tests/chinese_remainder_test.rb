// Tests for the Chinese Remainder Theorem component

test "chinese remainder theorem mirrors the Mathlib congruence statement"
    import ChineseRemainder as crt

    set thm to crt.get_theorem()
    expect thm.name to be "chinese_remainder"
    expect thm.params[0] to be "m : Nat"
    expect thm.params[1] to be "n : Nat"
    expect thm.params[2] to be "a : Nat"
    expect thm.params[3] to be "b : Nat"
    expect thm.params[4] to be "h : n.Coprime m"

    set m_forall to thm.statement
    expect m_forall.kind to be "forall"
    expect m_forall.param to be "m"
    expect m_forall.type to be "Nat"

    set n_forall to m_forall.body
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set a_forall to n_forall.body
    expect a_forall.kind to be "forall"
    expect a_forall.param to be "a"
    expect a_forall.type to be "Nat"

    set b_forall to a_forall.body
    expect b_forall.kind to be "forall"
    expect b_forall.param to be "b"
    expect b_forall.type to be "Nat"

    set implication to b_forall.body
    expect implication.kind to be "implies"
    expect implication.premise.kind to be "predicate"
    expect implication.premise.name to be "Coprime"
    expect implication.premise.args[0] to be "n"
    expect implication.premise.args[1] to be "m"

    set exists_x to implication.conclusion
    expect exists_x.kind to be "exists"
    expect exists_x.param to be "x"
    expect exists_x.type to be "Nat"

    set both_congruences to exists_x.body
    expect both_congruences.kind to be "and"
    expect both_congruences.left.kind to be "predicate"
    expect both_congruences.left.name to be "ModEq"
    expect both_congruences.left.args[0] to be "x"
    expect both_congruences.left.args[1] to be "a"
    expect both_congruences.left.args[2] to be "n"
    expect both_congruences.right.kind to be "predicate"
    expect both_congruences.right.name to be "ModEq"
    expect both_congruences.right.args[0] to be "x"
    expect both_congruences.right.args[1] to be "b"
    expect both_congruences.right.args[2] to be "m"
end

test "chinese remainder theorem translates to plain english"
    import Rean as rean
    import ChineseRemainder as crt

    set thm to crt.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'chinese_remainder': for every natural number m, for every natural number n, for every natural number a, for every natural number b, if n and m are coprime, then there exists some natural number x such that both x is congruent to a modulo n and x is congruent to b modulo m holds"
end

test "chinese remainder theorem passes the soundness audit"
    import Rean as rean
    import ChineseRemainder as crt

    set report to rean.audit(crt.get_theorem())

    expect report.sound to be yes
    expect contains(report.reason, "chinese_remainder") to be yes
    expect report.kernel_verified to be no
    expect contains(report.reason, "structural") to be yes
end

test "chinese remainder proof walkthrough follows the Mathlib construction"
    import Rean as rean
    import ChineseRemainder as crt

    set walk to rean.explain_proof(crt.get_theorem())

    expect contains(walk, "intro m n a b h") to be yes
    expect contains(walk, "Nat.chineseRemainder h a b") to be yes
    expect contains(walk, "exact ⟨x, hx⟩") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "chinese remainder statement survives a JSON AST roundtrip"
    import Rean as rean
    import ChineseRemainder as crt

    set statement to crt.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.body.body.body.conclusion.body.right.name to be "ModEq"
    expect restored.body.body.body.body.conclusion.body.right.args[2] to be "m"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "chinese remainder module exposes its own roundtrip verification"
    import ChineseRemainder as crt

    set report to crt.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "m"
    expect contains(report.text, "\"chinese_remainder\"") to be no
    expect contains(report.text, "\"forall\"") to be yes
end
