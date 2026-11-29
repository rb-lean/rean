// Canonical Theorem: Euclid's Theorem on the Infinitude of Primes
// Formal Lean 4 representation:
// theorem infinitude_of_primes (n : Nat) : ∃ p, Nat.Prime p ∧ p > n

module EuclidPrimes
    to get_theorem()
        set n_var to { kind: "var", name: "n" }
        set p_var to { kind: "var", name: "p" }
        
        set prime_p to { kind: "predicate", name: "Prime", target: "p" }
        set p_gt_n to { kind: "greater_than", left: p_var, right: n_var }
        set body_and to { kind: "and", left: prime_p, right: p_gt_n }
        
        set exists_p to { kind: "exists", param: "p", type: "Nat", body: body_and }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: exists_p }
        
        set steps to [ { kind: "tactic_step", tactic: "intro n", explanation: "Assume an arbitrary natural number n." }, { kind: "tactic_step", tactic: "set N := n! + 1", explanation: "Construct candidate N as the factorial of n plus one." }, { kind: "tactic_step", tactic: "obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_factor (N_gt_one)", explanation: "Since N > 1, obtain prime factor p dividing N." }, { kind: "tactic_step", tactic: "by_contra hle", explanation: "Proof by contradiction: suppose p <= n." }, { kind: "tactic_step", tactic: "have hdiv2 : p ∣ n! := ...", explanation: "Then p divides n!, implying p divides 1, contradiction." }, { kind: "tactic_step", tactic: "exact ⟨p, hp, not_le.mp hle⟩", explanation: "Conclude p is a prime strictly greater than n." } ]
        
        give back { kind: "theorem", name: "infinitude_of_primes", params: ["n : Nat"], statement: forall_n, proof_steps: steps }
    end

    export all
end
