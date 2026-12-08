// Canonical Theorem: Euclid's Lemma
// Formal Lean 4 representation (self-contained core proof):
//
// namespace Nat
// def Prime (p : Nat) : Prop :=
//   2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
// end Nat
//
// theorem euclid_lemma :
//     ∀ {p a b : Nat}, Nat.Prime p → p ∣ a*b → p ∣ a ∨ p ∣ b
//
// The Lean proof first shows `Nat.Coprime p a` from `Nat.Prime p` and the
// assumption `¬ p ∣ a`: the gcd of `p` and `a` divides the prime `p`, so it is
// either `1` or `p`; the second case would give `p ∣ a`.  The primality and gcd
// lemmas imported by the formalization are `Nat.Prime` (defined in
// `lean/euclid_lemma.lean`) and `Nat.Coprime.dvd_of_dvd_mul_left` (from
// `Init.Data.Nat.Coprime`).  The divisor-product lemma then removes the `a`
// factor and yields `p ∣ b`.  The Lean file is `lean/euclid_lemma.lean`.

module EuclidLemma
    to get_imports()
        give back [ "Init.Data.Nat.Gcd", "Init.Data.Nat.Coprime", "Nat.Prime", "Nat.Coprime.dvd_of_dvd_mul_left" ]
    end

    to get_dvd_product()
        set p_var to { kind: "var", name: "p" }
        set product_var to { kind: "var", name: "a*b" }
        give back { kind: "predicate", name: "Dvd", args: [p_var, product_var] }
    end

    to get_disjunction()
        set p_var to { kind: "var", name: "p" }
        set a_var to { kind: "var", name: "a" }
        set b_var to { kind: "var", name: "b" }
        set dvd_a to { kind: "predicate", name: "Dvd", args: [p_var, a_var] }
        set dvd_b to { kind: "predicate", name: "Dvd", args: [p_var, b_var] }
        give back { kind: "or", left: dvd_a, right: dvd_b }
    end

    to get_theorem()
        set p_var to { kind: "var", name: "p" }
        set prime_p to { kind: "predicate", name: "Prime", args: [p_var] }
        set dvd_product to get_dvd_product()
        set conclusion to get_disjunction()
        set implication to { kind: "implies", premise: dvd_product, conclusion: conclusion }
        set statement to { kind: "implies", premise: prime_p, conclusion: implication }
        set b_forall to { kind: "forall", param: "b", type: "Nat", body: statement }
        set a_forall to { kind: "forall", param: "a", type: "Nat", body: b_forall }
        set p_forall to { kind: "forall", param: "p", type: "Nat", body: a_forall }

        set steps to [ { kind: "tactic_step", tactic: "intro p a b hp h", explanation: "Fix natural numbers p, a, and b, a proof hp that p is prime, and a proof h that p divides the product a*b." }, { kind: "tactic_step", tactic: "by_cases hpa : p ∣ a", explanation: "Split on whether p already divides a; in the positive case Or.inl closes the disjunction immediately." }, { kind: "tactic_step", tactic: "have hcop : Nat.Coprime p a := coprime_of_not_dvd hp hpa", explanation: "In the negative case, gcd p a divides the prime p, so it is either 1 or p; it cannot be p because p does not divide a, hence gcd p a = 1." }, { kind: "tactic_step", tactic: "exact Or.inr (hcop.dvd_of_dvd_mul_left h)", explanation: "Apply the divisor-product lemma Nat.Coprime.dvd_of_dvd_mul_left to remove the a factor from p ∣ a*b and conclude p divides b." } ]

        give back { kind: "theorem", name: "euclid_lemma", params: ["p : Nat", "a : Nat", "b : Nat", "hp : Nat.Prime p", "h : p ∣ a*b"], statement: p_forall, proof_steps: steps, imports: get_imports() }
    end

    to get_statement()
        give back get_theorem().statement
    end

    to verify_roundtrip()
        set statement to get_theorem().statement
        set before_text to json.stringify(statement)
        set restored to json.parse(before_text)
        set after_text to json.stringify(restored)
        if before_text is after_text then
            give back { ok: yes, reason: "AST round-trip preserved the complete node structure.", ast: restored, text: before_text }
        end
        give back { ok: no, reason: "AST round-trip altered the serialized node structure.", ast: restored, text: before_text }
    end

    export all
end
