// Canonical Theorem: Irrationality of the Square Root of 2
// Formal Lean 4 / Mathlib representation:
// theorem irrational_sqrt_two : Irrational (Real.sqrt 2) := by
//   simpa using Nat.prime_two.irrational_sqrt
//
// Mathlib reduction:
// theorem Nat.Prime.irrational_sqrt {p : Nat} (hp : Nat.Prime p) : Irrational (Real.sqrt p) :=
//   irrational_sqrt_natCast_iff.mpr hp.not_isSquare

module Sqrt2Irrational
    to get_theorem()
        set irrational_stmt to { kind: "predicate", name: "Irrational", target: "Real.sqrt 2" }

        set steps to [ { kind: "tactic_step", tactic: "simpa using Nat.prime_two.irrational_sqrt", explanation: "Instantiate Mathlib's prime square-root lemma at p = 2 and simplify the natural-number coercion inside Real.sqrt." }, { kind: "tactic_step", tactic: "apply Nat.Prime.irrational_sqrt", explanation: "The applied lemma reduces the goal to proving that p is prime by way of irrational_sqrt_natCast_iff and Nat.Prime.not_isSquare." }, { kind: "tactic_step", tactic: "exact Nat.prime_two", explanation: "The kernel-checked fact that 2 is prime discharges the remaining obligation." } ]

        give back { kind: "theorem", name: "irrational_sqrt_two", params: [], statement: irrational_stmt, proof_steps: steps }
    end

    export all
end
