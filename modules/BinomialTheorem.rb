// Canonical Theorem: The Binomial Expansion Identity
// Formal Lean 4 / Mathlib representation:
// theorem add_pow [CommSemiring R] (a b : R) (n : Nat) :
//     (a + b)^n = sum_{k in Finset.range (n + 1)} a^k * b^(n - k) * Nat.choose n k
//
// Real-valued specialisation used by Rean:
// theorem binomial_theorem (a b : Real) (n : Nat) :
//     (a + b)^n = sum_{k in Finset.range (n + 1)} Nat.choose n k * a^k * b^(n - k)

module BinomialTheorem
    to get_theorem()
        set left_expr to { kind: "var", name: "(a + b)^n" }
        set right_expr to { kind: "var", name: "sum over k in Finset.range (n + 1) of Nat.choose n k * a^k * b^(n - k)" }
        set binomial_identity to { kind: "equals", left: left_expr, right: right_expr }

        set forall_b to { kind: "forall", param: "b", type: "Real", body: binomial_identity }
        set forall_a to { kind: "forall", param: "a", type: "Real", body: forall_b }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: forall_a }

        set steps to [ { kind: "tactic_step", tactic: "intro n a b", explanation: "Fix an arbitrary natural number n and arbitrary real numbers a and b." }, { kind: "tactic_step", tactic: "induction n with", explanation: "Proceed by induction on n; the base case reduces to the singleton expansion of (a + b)^0." }, { kind: "tactic_step", tactic: "rw [pow_succ, ih, Finset.sum_range_succ]", explanation: "Apply the inductive hypothesis and split the final term from the binomial sum." }, { kind: "tactic_step", tactic: "rw [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self]", explanation: "Rewrite the endpoint binomial coefficients using Pascal's identity and the boundary values." }, { kind: "tactic_step", tactic: "ring_nf", explanation: "Normalize both sides as polynomials and close the remaining algebraic identity." } ]

        give back { kind: "theorem", name: "binomial_theorem", params: ["n : Nat", "a : Real", "b : Real"], statement: forall_n, proof_steps: steps }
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
