// Tests for Euclid's Lemma component

test "euclid lemma theorem mirrors the prime divisor statement"
    import EuclidLemma as euclid_lemma

    set thm to euclid_lemma.get_theorem()
    expect thm.name to be "euclid_lemma"
    expect thm.params[0] to be "p : Nat"
    expect thm.params[1] to be "a : Nat"
    expect thm.params[2] to be "b : Nat"
    expect thm.params[3] to be "hp : Nat.Prime p"
    expect thm.params[4] to be "h : p ∣ a*b"

    set p_forall to thm.statement
    expect p_forall.kind to be "forall"
    expect p_forall.param to be "p"
    expect p_forall.type to be "Nat"

    set a_forall to p_forall.body
    expect a_forall.kind to be "forall"
    expect a_forall.param to be "a"
    expect a_forall.type to be "Nat"

    set b_forall to a_forall.body
    expect b_forall.kind to be "forall"
    expect b_forall.param to be "b"
    expect b_forall.type to be "Nat"

    set prime_hypothesis to b_forall.body
    expect prime_hypothesis.kind to be "implies"
    expect prime_hypothesis.premise.kind to be "predicate"
    expect prime_hypothesis.premise.name to be "Prime"
    expect prime_hypothesis.premise.args[0].kind to be "var"
    expect prime_hypothesis.premise.args[0].name to be "p"

    set divisor_hypothesis to prime_hypothesis.conclusion
    expect divisor_hypothesis.kind to be "implies"
    set dvd_product to divisor_hypothesis.premise
    expect dvd_product.kind to be "predicate"
    expect dvd_product.name to be "Dvd"
    expect dvd_product.args[0].name to be "p"
    expect dvd_product.args[1].name to be "a*b"

    set disjunction to divisor_hypothesis.conclusion
    expect disjunction.kind to be "or"
    expect disjunction.left.kind to be "predicate"
    expect disjunction.left.name to be "Dvd"
    expect disjunction.left.args[0].name to be "p"
    expect disjunction.left.args[1].name to be "a"
    expect disjunction.right.kind to be "predicate"
    expect disjunction.right.name to be "Dvd"
    expect disjunction.right.args[0].name to be "p"
    expect disjunction.right.args[1].name to be "b"
end

test "euclid lemma exposes the primality and gcd imports"
    import EuclidLemma as euclid_lemma

    set imports to euclid_lemma.get_imports()
    expect is_list(imports) to be yes
    expect length(imports) to be 4
    expect contains(imports[0], "Init.Data.Nat.Gcd") to be yes
    expect contains(imports[1], "Init.Data.Nat.Coprime") to be yes
    expect imports[2] to be "Nat.Prime"
    expect imports[3] to be "Nat.Coprime.dvd_of_dvd_mul_left"
    expect euclid_lemma.get_theorem().imports[3] to be "Nat.Coprime.dvd_of_dvd_mul_left"
end

test "euclid lemma translates to plain english"
    import Rean as rean
    import EuclidLemma as euclid_lemma

    set thm to euclid_lemma.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect contains(translation, "euclid_lemma") to be yes
    expect contains(translation, "for every natural number p") to be yes
    expect contains(translation, "for every natural number a") to be yes
    expect contains(translation, "for every natural number b") to be yes
    expect contains(translation, "p is a prime number") to be yes
    expect contains(translation, "p divides a*b") to be yes
    expect contains(translation, "either p divides a or p divides b") to be yes
end

test "euclid lemma passes the structural soundness audit"
    import Rean as rean
    import EuclidLemma as euclid_lemma

    set report to rean.audit(euclid_lemma.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "euclid_lemma") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no
end

test "euclid lemma proof walkthrough follows the gcd argument"
    import Rean as rean
    import EuclidLemma as euclid_lemma

    set walk to rean.explain_proof(euclid_lemma.get_theorem())

    expect contains(walk, "by_cases hpa") to be yes
    expect contains(walk, "Nat.Coprime p a") to be yes
    expect contains(walk, "gcd p a") to be yes
    expect contains(walk, "Nat.Coprime.dvd_of_dvd_mul_left") to be yes
    expect contains(walk, "Or.inr") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "euclid lemma statement survives a JSON AST roundtrip"
    import Rean as rean
    import EuclidLemma as euclid_lemma

    set statement to euclid_lemma.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.param to be "p"
    expect restored.body.body.body.kind to be "implies"
    expect restored.body.body.body.conclusion.premise.name to be "Dvd"
    expect restored.body.body.body.conclusion.conclusion.kind to be "or"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "euclid lemma module exposes its own roundtrip verification"
    import EuclidLemma as euclid_lemma

    set report to euclid_lemma.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "p"
    expect contains(report.text, "\"euclid_lemma\"") to be no
    expect contains(report.text, "\"forall\"") to be yes
end

test "euclid lemma Lean source is proof-complete and covers the gcd strategy"
    set lean_src to files_read("lean/euclid_lemma.lean")

    expect contains(lean_src, "def Prime") to be yes
    expect contains(lean_src, "theorem coprime_of_not_dvd") to be yes
    expect contains(lean_src, "Nat.gcd_dvd_left") to be yes
    expect contains(lean_src, "Nat.gcd_dvd_right") to be yes
    expect contains(lean_src, "Nat.Coprime.dvd_of_dvd_mul_left") to be yes
    expect contains(lean_src, "theorem euclid_lemma") to be yes
    expect contains(lean_src, "theorem euclid_lemma_forall") to be yes
    expect contains(lean_src, "Nat.Prime p → p ∣ a*b → p ∣ a ∨ p ∣ b") to be yes
    expect contains(lean_src, "#print axioms euclid_lemma") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
    expect contains(lean_src, "sorryAx") to be no
end

test "euclid lemma validator rejects malformed divisor predicates"
    import Rean as rean

    set missing_name to rean.validate_ast({ kind: "predicate", args: [ { kind: "var", name: "p" }, { kind: "var", name: "a" } ] })
    expect missing_name.valid to be no
    set missing_args to rean.validate_ast({ kind: "predicate", name: "Dvd" })
    expect missing_args.valid to be no
    expect contains(missing_args.error, "predicate") to be yes

    set valid_dvd to rean.validate_ast({ kind: "predicate", name: "Dvd", args: [ { kind: "var", name: "p" }, { kind: "var", name: "a*b" } ] })
    expect valid_dvd.valid to be yes
end
