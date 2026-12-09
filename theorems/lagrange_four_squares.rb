// Canonical Theorem: Lagrange's Four-Square Theorem
// Formal Lean 4 representation (self-contained core proof):
// def IsSumFourSquares (n : Nat) : Prop :=
//   ∃ a b c d : Int, (n : Int) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
//
// theorem euler_four_squares (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
//     (a1^2 + a2^2 + a3^2 + a4^2) * (b1^2 + b2^2 + b3^2 + b4^2) =
//       (a1*b1 - a2*b2 - a3*b3 - a4*b4)^2 +
//       (a1*b2 + a2*b1 + a3*b4 - a4*b3)^2 +
//       (a1*b3 - a2*b4 + a3*b1 + a4*b2)^2 +
//       (a1*b4 + a2*b3 - a3*b2 + a4*b1)^2
//
// theorem lagrange_four_squares (n : Nat) :
//     ∃ a b c d : Int, (n : Int) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
//
// Proof outline (core Lean, no Mathlib): Euler's four-square identity gives
// closure under multiplication.  Every n >= 2 has a prime factor, so strong
// induction reduces the theorem to primes.  For an odd prime p, a modular
// pigeonhole argument yields x,y with x^2 + y^2 + 1 ≡ 0 (mod p), hence a
// multiple m*p (0 < m < p) that is a sum of four squares.  A descent step
// (centered modular representatives plus Euler's identity) shrinks m until
// m = 1.  The Lean file is `lean/lagrange_four_squares.lean`.

module LagrangeFourSquares
    to get_four_square_sum(n_name, a_name, b_name, c_name, d_name)
        set a_sq to { kind: "pow", base: { kind: "var", name: a_name }, exponent: { kind: "const", name: "2" } }
        set b_sq to { kind: "pow", base: { kind: "var", name: b_name }, exponent: { kind: "const", name: "2" } }
        set c_sq to { kind: "pow", base: { kind: "var", name: c_name }, exponent: { kind: "const", name: "2" } }
        set d_sq to { kind: "pow", base: { kind: "var", name: d_name }, exponent: { kind: "const", name: "2" } }
        set ab to { kind: "add", left: a_sq, right: b_sq }
        set abc to { kind: "add", left: ab, right: c_sq }
        set abcd to { kind: "add", left: abc, right: d_sq }
        give back { kind: "equals", left: { kind: "var", name: n_name }, right: abcd }
    end

    to get_statement()
        set eq to get_four_square_sum("n", "a", "b", "c", "d")
        set exists_d to { kind: "exists", param: "d", type: "Int", body: eq }
        set exists_c to { kind: "exists", param: "c", type: "Int", body: exists_d }
        set exists_b to { kind: "exists", param: "b", type: "Int", body: exists_c }
        set exists_a to { kind: "exists", param: "a", type: "Int", body: exists_b }
        give back { kind: "forall", param: "n", type: "Nat", body: exists_a }
    end

    to get_euler_identity_step()
        give back { kind: "tactic_step", tactic: "have hmul := euler_four_squares a1 a2 a3 a4 b1 b2 b3 b4", explanation: "Apply Euler's four-square identity: the product of two sums of four integer squares is again a sum of four integer squares, giving closure under multiplication." }
    end

    to get_descent_step()
        give back { kind: "tactic_step", tactic: "apply descent_step", explanation: "Descent step: from a representation m*p as a sum of four squares with 1 < m < p, choose centered modular representatives and use Euler's identity to obtain a smaller positive multiple r*p with r < m." }
    end

    to get_modular_step()
        give back { kind: "tactic_step", tactic: "obtain ⟨x, y, hxy⟩ := exists_sum_two_squares_add_one_mod_prime hp", explanation: "Use a modular arithmetic pigeonhole argument on quadratic residues modulo the odd prime p to find x, y with x^2 + y^2 + 1 divisible by p, yielding an initial multiple m*p that is a sum of four squares." }
    end

    to get_theorem()
        set steps to [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix an arbitrary natural number n." }, { kind: "tactic_step", tactic: "induction n using Nat.strongRecOn with | ind n ih => ?_", explanation: "Proceed by strong induction on n, reducing the problem to prime factors and base cases." }, { kind: "tactic_step", tactic: "by_cases hn0 : n = 0; by_cases hn1 : n = 1", explanation: "Handle the base cases n = 0 and n = 1 with explicit four-square witnesses (0,0,0,0) and (1,0,0,0)." }, { kind: "tactic_step", tactic: "obtain ⟨p, hp, hpd⟩ := exists_prime_factor n hn2", explanation: "For n >= 2, extract a prime divisor p of n so Euler's identity can combine prime representations." }, { kind: "tactic_step", tactic: "obtain ⟨x, y, hxy⟩ := exists_sum_two_squares_add_one_mod_prime hp", explanation: "Use a modular arithmetic pigeonhole argument on quadratic residues modulo the odd prime p to find x, y with x^2 + y^2 + 1 divisible by p, yielding an initial multiple m*p that is a sum of four squares." }, { kind: "tactic_step", tactic: "apply descent_step", explanation: "Descent step: from a representation m*p as a sum of four squares with 1 < m < p, choose centered modular representatives and use Euler's identity to obtain a smaller positive multiple r*p with r < m." }, { kind: "tactic_step", tactic: "have hmul := euler_four_squares a1 a2 a3 a4 b1 b2 b3 b4", explanation: "Apply Euler's four-square identity: the product of two sums of four integer squares is again a sum of four integer squares, giving closure under multiplication." }, { kind: "tactic_step", tactic: "exact IsSumFourSquares.mul hp4 hq4", explanation: "Combine the four-square representation of the prime factor p with the inductive representation of n / p to conclude n is a sum of four squares." } ]

        give back { kind: "theorem", name: "lagrange_four_squares", params: ["n : Nat"], statement: get_statement(), proof_steps: steps }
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
        give back _roundtrip(get_theorem().statement)
    end

    export all
end
