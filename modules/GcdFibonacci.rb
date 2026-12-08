// Canonical Theorem: GCD of Fibonacci Numbers
// Formal Lean 4 representation (self-contained core proof):
// def fib : Nat -> Nat
//   | 0 => 0
//   | 1 => 1
//   | n + 2 => fib (n + 1) + fib n
//
// theorem gcd_fibonacci (m n : Nat) :
//     Nat.gcd (fib m) (fib n) = fib (Nat.gcd m n)
//
// The proof follows the Euclidean algorithm.  It first proves the Fibonacci
// addition formula fib (a + b) = fib (a + 1) * fib b + fib a * fib (b - 1)
// for 0 < b, and that consecutive Fibonacci numbers are coprime.  Combining
// these gives gcd (fib (n + m)) (fib m) = gcd (fib n) (fib m), which is
// iterated to gcd (fib m) (fib (k * m + r)) = gcd (fib m) (fib r) and hence
// gcd (fib m) (fib n) = gcd (fib (n % m)) (fib m).  Strong recursion from
// Nat.gcd.induction closes the base case m = 0 and reduces the successor case
// with Nat.gcd_rec.  The Lean file is `lean/gcd_fibonacci.lean`.

import Rean

module GcdFibonacci
    to _gcd_of(a, b)
        give back { kind: "predicate", name: "Gcd", args: [a, b] }
    end

    to _dvd_of(a, b)
        give back { kind: "predicate", name: "Dvd", args: [a, b] }
    end

    to get_fib_definition()
        set fib_zero to { kind: "equals", left: { kind: "app", fn: { kind: "const", name: "fib" }, arg: { kind: "const", name: "0" } }, right: { kind: "const", name: "0" } }
        set fib_one to { kind: "equals", left: { kind: "app", fn: { kind: "const", name: "fib" }, arg: { kind: "const", name: "1" } }, right: { kind: "const", name: "1" } }
        set fib_step to { kind: "equals", left: { kind: "app", fn: { kind: "const", name: "fib" }, arg: { kind: "var", name: "n + 2" } }, right: { kind: "var", name: "fib (n + 1) + fib n" } }
        give back { sequence: "fib", equations: [fib_zero, fib_one, fib_step] }
    end

    to get_fib_recurrence()
        give back get_fib_definition()
    end

    to get_recurrence()
        give back get_fib_definition()
    end

    to get_theorem()
        set gcd_fib to _gcd_of({ kind: "const", name: "fib m" }, { kind: "const", name: "fib n" })
        set gcd_index to _gcd_of({ kind: "var", name: "m" }, { kind: "var", name: "n" })
        set fib_gcd_index to { kind: "app", fn: { kind: "const", name: "fib" }, arg: gcd_index }
        set identity to { kind: "equals", left: gcd_fib, right: fib_gcd_index }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: identity }
        set forall_m to { kind: "forall", param: "m", type: "Nat", body: forall_n }

        set steps to [ { kind: "tactic_step", tactic: "intro m n", explanation: "Fix arbitrary natural numbers m and n." }, { kind: "tactic_step", tactic: "induction m, n using Nat.gcd.induction", explanation: "Run strong recursion on the Euclidean algorithm. The zero case m = 0 is the base case and the successor case has 0 < m with the inductive hypothesis for (n % m, m)." }, { kind: "tactic_step", tactic: "· simp [fib]", explanation: "When m = 0, Nat.gcd 0 (fib n) is fib n, and fib (Nat.gcd 0 n) is also fib n, so the identity holds by the Fibonacci base equation." }, { kind: "tactic_step", tactic: "· rw [Nat.gcd_rec m n]", explanation: "For 0 < m, replace Nat.gcd m n by Nat.gcd (n % m) m using the Euclidean recursion Nat.gcd_rec." }, { kind: "tactic_step", tactic: "· rw [fib_gcd_mod m n hm]", explanation: "Use the fib_add addition formula and the coprimality of consecutive Fibonacci numbers to rewrite gcd (fib m) (fib n) as gcd (fib (n % m)) (fib m)." }, { kind: "tactic_step", tactic: "· exact ih", explanation: "The inductive hypothesis is exactly gcd (fib (n % m)) (fib m) = fib (Nat.gcd (n % m) m), which closes the successor case." } ]

        give back { kind: "theorem", name: "gcd_fibonacci", params: ["m : Nat", "n : Nat"], statement: forall_m, proof_steps: steps }
    end

    to get_addition_lemma()
        set lhs to { kind: "const", name: "fib (a + b)" }
        set rhs to { kind: "const", name: "fib (a + 1) * fib b + fib a * fib (b - 1)" }
        set identity to { kind: "equals", left: lhs, right: rhs }
        set positive_b to { kind: "greater_than", left: { kind: "var", name: "b" }, right: { kind: "const", name: "0" } }
        set implication to { kind: "implies", premise: positive_b, conclusion: identity }
        set forall_b to { kind: "forall", param: "b", type: "Nat", body: implication }
        set forall_a to { kind: "forall", param: "a", type: "Nat", body: forall_b }

        set steps to [ { kind: "tactic_step", tactic: "intro a b hb", explanation: "Fix natural numbers a and b together with the hypothesis 0 < b." }, { kind: "tactic_step", tactic: "fib_add_succ a (b - 1)", explanation: "Apply the successor addition formula fib (a + (b - 1) + 1) = fib (a + 1) * fib b + fib a * fib (b - 1)." }, { kind: "tactic_step", tactic: "omega", explanation: "Use 0 < b to identify a + (b - 1) + 1 with a + b and (b - 1) + 1 with b." } ]

        give back { kind: "theorem", name: "fib_add", params: ["a : Nat", "b : Nat", "hb : 0 < b"], statement: forall_a, proof_steps: steps }
    end

    to get_fib_addition_lemma()
        give back get_addition_lemma()
    end

    to get_addition_identity()
        give back get_addition_lemma()
    end

    to get_coprime_lemma()
        set gcd_consecutive to _gcd_of({ kind: "const", name: "fib n" }, { kind: "const", name: "fib (n + 1)" })
        set identity to { kind: "equals", left: gcd_consecutive, right: { kind: "const", name: "1" } }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: identity }

        set steps to [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix an arbitrary natural number n." }, { kind: "tactic_step", tactic: "induction n with", explanation: "Proceed by induction on n. The base case uses gcd (fib 0) (fib 1) = gcd 0 1 = 1." }, { kind: "tactic_step", tactic: "rw [fib_add_two n, Nat.gcd_self_add_right]", explanation: "Expand fib (n + 2) as fib (n + 1) + fib n, then remove the repeated fib (n + 1) from the gcd." }, { kind: "tactic_step", tactic: "rw [Nat.gcd_comm]; exact ih", explanation: "Commute the gcd arguments and apply the inductive hypothesis." } ]

        give back { kind: "theorem", name: "fib_coprime_succ", params: ["n : Nat"], statement: forall_n, proof_steps: steps }
    end

    to get_gcd_add_lemma()
        set lhs to _gcd_of({ kind: "const", name: "fib (n + m)" }, { kind: "const", name: "fib m" })
        set rhs to _gcd_of({ kind: "const", name: "fib n" }, { kind: "const", name: "fib m" })
        set identity to { kind: "equals", left: lhs, right: rhs }
        set positive_m to { kind: "greater_than", left: { kind: "var", name: "m" }, right: { kind: "const", name: "0" } }
        set implication to { kind: "implies", premise: positive_m, conclusion: identity }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: implication }
        set forall_m to { kind: "forall", param: "m", type: "Nat", body: forall_n }

        set steps to [ { kind: "tactic_step", tactic: "intro m n hm", explanation: "Fix natural numbers m and n with 0 < m." }, { kind: "tactic_step", tactic: "rw [fib_add n m hm]", explanation: "Expand fib (n + m) as fib (n + 1) * fib m + fib n * fib (m - 1)." }, { kind: "tactic_step", tactic: "rw [Nat.gcd_mul_left_add_right]", explanation: "Since fib m divides the first summand, the gcd may drop it and keep only fib n * fib (m - 1)." }, { kind: "tactic_step", tactic: "have hcop : Nat.gcd (fib m) (fib (m - 1)) = 1", explanation: "Consecutive Fibonacci numbers are coprime, which supplies the hypothesis hcop." }, { kind: "tactic_step", tactic: "rw [Nat.gcd_mul_right_right_of_gcd_eq_one hcop]", explanation: "Use hcop to remove the factor fib (m - 1) from the gcd." } ]

        give back { kind: "theorem", name: "fib_gcd_add", params: ["m : Nat", "n : Nat", "hm : 0 < m"], statement: forall_m, proof_steps: steps }
    end

    to get_gcd_step_lemma()
        set lhs to _gcd_of({ kind: "const", name: "fib m" }, { kind: "const", name: "fib n" })
        set rhs to _gcd_of({ kind: "const", name: "fib (n % m)" }, { kind: "const", name: "fib m" })
        set identity to { kind: "equals", left: lhs, right: rhs }
        set positive_m to { kind: "greater_than", left: { kind: "var", name: "m" }, right: { kind: "const", name: "0" } }
        set implication to { kind: "implies", premise: positive_m, conclusion: identity }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: implication }
        set forall_m to { kind: "forall", param: "m", type: "Nat", body: forall_n }

        set steps to [ { kind: "tactic_step", tactic: "intro m n hm", explanation: "Fix natural numbers m and n with 0 < m." }, { kind: "tactic_step", tactic: "fib_gcd_mul_add m (n % m) (n / m) hm", explanation: "Iterate the Euclidean shift across the quotient n / m to reduce a multiple of m." }, { kind: "tactic_step", tactic: "rw [Nat.mul_comm, Nat.div_add_mod]", explanation: "Use the division algorithm n / m * m + n % m = n to replace the multiple-plus-remainder index by n." }, { kind: "tactic_step", tactic: "rw [Nat.gcd_comm]", explanation: "Commute the gcd arguments to match the reduction form gcd (fib (n % m)) (fib m)." } ]

        give back { kind: "theorem", name: "fib_gcd_mod", params: ["m : Nat", "n : Nat", "hm : 0 < m"], statement: forall_m, proof_steps: steps }
    end

    to get_divisibility_lemma()
        set divides_indices to _dvd_of({ kind: "var", name: "m" }, { kind: "var", name: "n" })
        set divides_values to _dvd_of({ kind: "const", name: "fib m" }, { kind: "const", name: "fib n" })
        set implication to { kind: "implies", premise: divides_indices, conclusion: divides_values }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: implication }
        set forall_m to { kind: "forall", param: "m", type: "Nat", body: forall_n }

        set steps to [ { kind: "tactic_step", tactic: "intro m n h", explanation: "Fix natural numbers m and n together with a proof that m divides n." }, { kind: "tactic_step", tactic: "by_cases hm : m = 0", explanation: "Split on whether the divisor m is zero." }, { kind: "tactic_step", tactic: "· subst m; have hn : n = 0 := Nat.eq_zero_of_zero_dvd h; subst n; simp [fib]", explanation: "In the zero case, m divides n forces n = 0, and both Fibonacci values are zero." }, { kind: "tactic_step", tactic: "· have hpos : 0 < m := Nat.pos_of_ne_zero hm", explanation: "In the positive case, derive the hypothesis hpos that 0 < m." }, { kind: "tactic_step", tactic: "have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd h", explanation: "Since m divides n, the remainder n % m is zero." }, { kind: "tactic_step", tactic: "have hg := fib_gcd_mod m n hpos", explanation: "Apply the reduction lemma fib_gcd_mod to obtain hg: gcd (fib m) (fib n) = gcd (fib (n % m)) (fib m)." }, { kind: "tactic_step", tactic: "rw [hmod] at hg; simp [fib] at hg", explanation: "Rewrite the zero remainder in hg so the gcd becomes gcd (fib 0) (fib m) = fib m." }, { kind: "tactic_step", tactic: "exact (Nat.gcd_eq_left_iff_dvd).1 hg", explanation: "A gcd equal to fib m precisely means that fib m divides fib n, closing the goal from hg." } ]

        give back { kind: "theorem", name: "fib_dvd_of_dvd", params: ["m : Nat", "n : Nat", "h : m ∣ n"], statement: forall_m, proof_steps: steps }
    end

    to get_divisibility()
        give back get_divisibility_lemma()
    end

    to get_fib_divisibility()
        give back get_divisibility_lemma()
    end

    to get_divisibility_lemmas()
        give back [ get_divisibility_lemma() ]
    end

    to get_gcd_identity()
        give back get_theorem()
    end

    to get_lemmas()
        give back [ get_addition_lemma(), get_coprime_lemma(), get_gcd_add_lemma(), get_gcd_step_lemma(), get_divisibility_lemma() ]
    end

    to get_fib_lemmas()
        give back get_lemmas()
    end

    to get_statement()
        give back get_theorem().statement
    end

    to verify_roundtrip()
        set statement to get_theorem().statement
        give back Rean.verify_roundtrip_ast(statement)
    end

    export all
end
