// Canonical Theorem: Euclid's Infinitude of Primes
// Formal Lean 4 representation (self-contained core proof):
//
// namespace Nat
// def Prime (p : Nat) : Prop :=
//   2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
// end Nat
//
// theorem infinitude_of_primes : ∀ n : Nat, ∃ p : Nat, n < p ∧ Nat.Prime p
//
// The construction takes the factorial candidate N = n! + 1.  Since N ≥ 2,
// strong induction produces a prime divisor p of N.  If p ≤ n then p divides
// n!, while p also divides n! + 1; hence p divides the difference 1 and must
// equal 1, contradicting 2 ≤ p.  Therefore n < p, which is Euclid's theorem
// that the primes are infinite.  The Lean file is
// `lean/infinitude_of_primes.lean`.

module InfinitudeOfPrimes
    to make_var(name)
        give back { kind: "var", name: name }
    end

    to make_const(name)
        give back { kind: "const", name: name }
    end

    to make_predicate(name, args)
        give back { kind: "predicate", name: name, args: args }
    end

    to make_greater_than(left, right)
        give back { kind: "greater_than", left: left, right: right }
    end

    to make_and(left, right)
        give back { kind: "and", left: left, right: right }
    end

    // The Lean module imports read by `lean/infinitude_of_primes.lean`.
    to get_imports()
        give back [ "Init", "Init.Data.Nat.Lemmas", "Init.Data.Nat.Dvd", "Init.Omega" ]
    end

    // Declarations and lemmas used by the proof.  `Nat.Prime` is defined
    // locally in the Lean file and the remaining names are lemmas, so none of
    // them are importable modules.
    to get_dependencies()
        give back [ "Nat.Prime", "Nat.strongRecOn", "Nat.dvd_sub", "Nat.dvd_one" ]
    end

    // The factorial candidate n! + 1 used in the proof.
    to get_factorial_candidate()
        give back make_var("fact n + 1")
    end

    to get_candidate()
        give back get_factorial_candidate()
    end

    // The prime predicate applied to the witness p.
    to get_prime_predicate()
        give back make_predicate("Prime", [ make_var("p") ])
    end

    // The lower bound n < p, encoded as p > n.
    to get_prime_exceeds_n()
        give back make_greater_than(make_var("p"), make_var("n"))
    end

    to get_bound()
        give back get_prime_exceeds_n()
    end

    // The conjunction n < p ∧ Nat.Prime p, in the same order as the Lean
    // theorem.
    to get_body()
        give back make_and(get_prime_exceeds_n(), get_prime_predicate())
    end

    // ∃ p : Nat, n < p ∧ Nat.Prime p.
    to get_existence()
        give back { kind: "exists", param: "p", type: "Nat", body: get_body() }
    end

    // The full statement ∀ n : Nat, ∃ p : Nat, n < p ∧ Nat.Prime p.
    to get_statement()
        give back { kind: "forall", param: "n", type: "Nat", body: get_existence() }
    end

    // An alternative Prime-first rendering, matching the canonical README text.
    to get_canonical_statement()
        set body to make_and(get_prime_predicate(), get_prime_exceeds_n())
        set existence to { kind: "exists", param: "p", type: "Nat", body: body }
        give back { kind: "forall", param: "n", type: "Nat", body: existence }
    end

    to get_proof_steps()
        give back [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix an arbitrary natural number n." }, { kind: "tactic_step", tactic: "have hN : 2 ≤ fact n + 1", explanation: "The factorial is positive, so the candidate N = n! + 1 is at least two." }, { kind: "tactic_step", tactic: "rcases exists_prime_dvd (fact n + 1) hN with ⟨p, hpprime, hpdvd⟩", explanation: "Strong induction on the size of N supplies a prime divisor p of n! + 1." }, { kind: "tactic_step", tactic: "by_cases hnp : n < p", explanation: "Split on the desired conclusion n < p; the positive branch closes immediately." }, { kind: "tactic_step", tactic: "have hpn : p ≤ n := Nat.le_of_not_lt hnp", explanation: "In the negative branch, p is at most n." }, { kind: "tactic_step", tactic: "have hppos : 0 < p := by have h := hpprime.1; omega", explanation: "Unpack the prime lower bound 2 ≤ p from hpprime and derive positivity of p." }, { kind: "tactic_step", tactic: "have hpdvdfact : p ∣ fact n := dvd_fact hppos hpn", explanation: "Since p is positive and p ≤ n, it divides the factorial n!." }, { kind: "tactic_step", tactic: "have hdvd1 : p ∣ (fact n + 1) - fact n := Nat.dvd_sub hpdvd hpdvdfact", explanation: "Apply Nat.dvd_sub to the two divisibilities to show p divides (n! + 1) - n!." }, { kind: "tactic_step", tactic: "have hdvdone : p ∣ 1 := by simpa using hdvd1", explanation: "The difference simplifies to 1, so p divides 1." }, { kind: "tactic_step", tactic: "have hp1 : p = 1 := Nat.dvd_one.mp hdvdone", explanation: "The only positive divisor of 1 is 1, giving p = 1." }, { kind: "tactic_step", tactic: "omega", explanation: "This contradicts the prime lower bound 2 ≤ p, so the negative branch is impossible." } ]
    end

    to get_theorem()
        give back { kind: "theorem", name: "infinitude_of_primes", params: ["n : Nat"], statement: get_statement(), proof_steps: get_proof_steps(), imports: get_imports() }
    end

    to get_theorem_prime_first()
        give back { kind: "theorem", name: "infinitude_of_primes", params: ["n : Nat"], statement: get_canonical_statement(), proof_steps: get_proof_steps(), imports: get_imports() }
    end

    to _roundtrip(statement)
        import Rean as rean
        try
            give back rean.verify_roundtrip_ast(statement)
        catch err
            give back { ok: no, reason: "AST round-trip failed: " + rean._sanitize_text(to_text(err)), ast: nothing, text: "" }
        end
    end

    to verify_roundtrip()
        give back _roundtrip(get_statement())
    end

    to verify_canonical_roundtrip()
        give back _roundtrip(get_canonical_statement())
    end

    export all
end
