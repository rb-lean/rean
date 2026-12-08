// Canonical Theorem: Irrationality of the Square Root of a Prime
// Formal Lean 4 representation (self-contained core proof):
//
// theorem sqrt_prime_irrational (p : Nat) (hp : Nat.Prime p) :
//     ¬ ∃ a b : Nat, Nat.Coprime a b ∧ 0 < b ∧ a*a = p*b*b
//
// theorem sqrt_prime_irrational_general (p : Nat) (hp : Nat.Prime p) :
//     ¬ ∃ a b : Nat, 0 < b ∧ a*a = p*b*b
//
// The reduced proof normalized a/b to lowest terms, so it carries the
// hypothesis Nat.Coprime a b.  From a*a = p*b*b and primality, Euclid's lemma
// gives p ∣ a.  Writing a = p*c and cancelling p gives p ∣ b*b, and Euclid's
// lemma again gives p ∣ b.  Then p divides gcd a b = 1, so p = 1, which
// contradicts 2 ≤ p.  The general statement follows by strong induction on b,
// repeatedly splitting a factor of p out of both a and b.
// The Lean file is `lean/sqrt_prime_irrational.lean`.

module SqrtPrimeIrrational
    to make_var(name)
        give back { kind: "var", name: name }
    end

    to make_equals(left, right)
        give back { kind: "equals", left: left, right: right }
    end

    to make_and(left, right)
        give back { kind: "and", left: left, right: right }
    end

    to make_not(operand)
        give back { kind: "not", operand: operand }
    end

    to make_implies(premise, conclusion)
        give back { kind: "implies", premise: premise, conclusion: conclusion }
    end

    to make_predicate(name, args)
        give back { kind: "predicate", name: name, args: args }
    end

    to get_imports()
        give back [ "Init.Data.Nat.Gcd", "Init.Data.Nat.Coprime", "Init.Data.Nat.Lemmas", "Init.Omega", "Init.Grind", "Nat.Prime", "Nat.Coprime.dvd_of_dvd_mul_left", "Nat.dvd_gcd" ]
    end

    to get_prime_hypothesis()
        give back make_predicate("Prime", [ make_var("p") ])
    end

    to get_coprime_hypothesis()
        give back make_predicate("Nat.Coprime", [ make_var("a"), make_var("b") ])
    end

    to get_positivity()
        give back { kind: "greater_than", left: make_var("b"), right: { kind: "const", name: "0" } }
    end

    to get_root_equation()
        give back make_equals(make_var("a*a"), make_var("p*b*b"))
    end

    to get_coprime_reduction()
        give back get_coprime_hypothesis()
    end

    to get_reduced_no_solution()
        set coprime to get_coprime_hypothesis()
        set positivity to get_positivity()
        set equation to get_root_equation()
        set body to make_and(make_and(coprime, positivity), equation)
        set exists_b to { kind: "exists", param: "b", type: "Nat", body: body }
        give back make_not({ kind: "exists", param: "a", type: "Nat", body: exists_b })
    end

    to get_general_no_solution()
        set body to make_and(get_positivity(), get_root_equation())
        set exists_b to { kind: "exists", param: "b", type: "Nat", body: body }
        give back make_not({ kind: "exists", param: "a", type: "Nat", body: exists_b })
    end

    to get_statement()
        set implication to make_implies(get_prime_hypothesis(), get_reduced_no_solution())
        give back { kind: "forall", param: "p", type: "Nat", body: implication }
    end

    to get_general_statement()
        set implication to make_implies(get_prime_hypothesis(), get_general_no_solution())
        give back { kind: "forall", param: "p", type: "Nat", body: implication }
    end

    to get_divisibility_steps()
        give back [ { kind: "tactic_step", tactic: "have hpaa : p ∣ a*a := ⟨b*b, by rw [h, Nat.mul_assoc]⟩", explanation: "Read p divides a*a directly from the equation a*a = p*b*b." }, { kind: "tactic_step", tactic: "rcases euclid_lemma hp hpaa with hpa | hpa", explanation: "Apply Euclid's lemma to p ∣ a*a; both disjuncts give p ∣ a." }, { kind: "tactic_step", tactic: "rcases hpa with ⟨c, hc⟩", explanation: "Write a = p*c for the cofactor supplied by p ∣ a." }, { kind: "tactic_step", tactic: "have hpb2 : p ∣ b*b", explanation: "Substitute a = p*c and cancel the common factor p to obtain p ∣ b*b." }, { kind: "tactic_step", tactic: "rcases euclid_lemma hp hpb2 with hpb | hpb", explanation: "Apply Euclid's lemma again to p ∣ b*b; both disjuncts give p ∣ b." } ]
    end

    to get_theorem()
        set steps to [ { kind: "tactic_step", tactic: "rintro ⟨a, b, hcop, hb, h⟩", explanation: "Fix the reduced positive solution a/b, its coprimality hypothesis Nat.Coprime a b, positivity of b, and the equation a*a = p*b*b." }, { kind: "tactic_step", tactic: "have hp2 : 2 ≤ p := hp.1", explanation: "Extract the lower bound 2 ≤ p from the prime hypothesis." }, { kind: "tactic_step", tactic: "have hpaa : p ∣ a*a", explanation: "Rewrite the equation a*a = p*b*b to expose the divisor p." }, { kind: "tactic_step", tactic: "have hpa : p ∣ a := by rcases euclid_lemma hp hpaa with hpa | hpa <;> exact hpa", explanation: "Euclid's lemma for primes turns p ∣ a*a into p ∣ a." }, { kind: "tactic_step", tactic: "rcases hpa with ⟨c, hc⟩", explanation: "Introduce the cofactor c with a = p*c." }, { kind: "tactic_step", tactic: "have hpb2 : p ∣ b*b", explanation: "Substitute a = p*c into a*a = p*b*b, rearrange with Nat.mul_assoc and grind, then cancel p with Nat.mul_left_cancel." }, { kind: "tactic_step", tactic: "have hpb : p ∣ b := by rcases euclid_lemma hp hpb2 with hpb | hpb <;> exact hpb", explanation: "Apply Euclid's lemma again to conclude p ∣ b." }, { kind: "tactic_step", tactic: "have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb", explanation: "A common divisor of a and b divides their gcd." }, { kind: "tactic_step", tactic: "have hcop' : Nat.gcd a b = 1 := hcop", explanation: "Read the coprimality reduction Nat.Coprime a b as gcd a b = 1." }, { kind: "tactic_step", tactic: "have hp1 : p = 1 := Nat.dvd_one.mp (hcop' ▸ hpg)", explanation: "Since p divides gcd a b = 1, p must equal 1." }, { kind: "tactic_step", tactic: "omega", explanation: "The conclusion p = 1 contradicts the prime lower bound 2 ≤ p." } ]
        give back { kind: "theorem", name: "sqrt_prime_irrational", params: ["p : Nat", "hp : Nat.Prime p"], statement: get_statement(), proof_steps: steps, imports: get_imports() }
    end

    to get_general_theorem()
        set steps to [ { kind: "tactic_step", tactic: "rintro ⟨a, b, hb, h⟩", explanation: "Fix a positive b and an arbitrary natural solution a of a*a = p*b*b." }, { kind: "tactic_step", tactic: "revert a; induction b using Nat.strongRecOn with | ind b ih", explanation: "Proceed by strong induction on b so that every smaller positive denominator is already known to be impossible." }, { kind: "tactic_step", tactic: "have hpa : p ∣ a := by rcases euclid_lemma hp hpaa with hpa | hpa <;> exact hpa", explanation: "Euclid's lemma yields p ∣ a from p ∣ a*a." }, { kind: "tactic_step", tactic: "have hpb : p ∣ b := by rcases euclid_lemma hp hpb2 with hpb | hpb <;> exact hpb", explanation: "After writing a = p*c and cancelling p, Euclid's lemma also yields p ∣ b." }, { kind: "tactic_step", tactic: "rcases hpb with ⟨d, hd⟩", explanation: "Write b = p*d, producing a strictly smaller positive denominator d because 2 ≤ p." }, { kind: "tactic_step", tactic: "have hc_eq : c*c = p*d*d", explanation: "Cancel p from both sides of the substituted equation to obtain a new solution with denominator d." }, { kind: "tactic_step", tactic: "exact ih d hdlt hdpos ⟨c, hc_eq⟩", explanation: "Apply the strong induction hypothesis to the smaller positive denominator d, giving the required contradiction." } ]
        give back { kind: "theorem", name: "sqrt_prime_irrational_general", params: ["p : Nat", "hp : Nat.Prime p"], statement: get_general_statement(), proof_steps: steps, imports: get_imports() }
    end

    to verify_roundtrip()
        import Rean as rean
        try
            give back rean.verify_roundtrip_ast(get_statement())
        catch err
            give back { ok: no, reason: "AST round-trip failed: " + rean._sanitize_text(to_text(err)) }
        end
    end

    to verify_general_roundtrip()
        import Rean as rean
        try
            give back rean.verify_roundtrip_ast(get_general_statement())
        catch err
            give back { ok: no, reason: "AST round-trip failed: " + rean._sanitize_text(to_text(err)) }
        end
    end

    export all
end
