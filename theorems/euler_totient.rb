// Canonical Theorem: Euler's Totient Divisor-Sum Identity
// Formal Lean 4 representation (self-contained core proof):
// theorem euler_totient (n : Nat) (hn : 0 < n) :
//     Nat.divisorSum Nat.totient n = n
//
// Equivalent counting form in the kernel proof:
// (pairs n).length = n, where (d, a) is in pairs n exactly when
// d ∣ n, a < d, and Nat.Coprime (a + 1) d.
//
// The Lean file proves the identity directly with the list bijection
// pairOf n / indexOf n and the lemmas pairs_length and pairs_length_eq.
// The Mathlib counterpart, Finset.sum (Nat.divisors n) Nat.totient = n
// via Finset.sum_bij and Nat.card_coprime, is recorded here for comparison
// but is not the proof used by lean/euler_totient.lean.

module EulerTotient
    to get_theorem()
        set n_expr to { kind: "var", name: "n" }
        set d_var to { kind: "var", name: "d" }
        set zero_expr to { kind: "const", name: "0" }
        set positive to { kind: "greater_than", left: n_expr, right: zero_expr }
        set totient_d to { kind: "app", fn: { kind: "const", name: "Nat.totient" }, arg: d_var }
        set divisors_n to { kind: "app", fn: { kind: "const", name: "Nat.divisors" }, arg: n_expr }
        set sum_expr to { kind: "divisor_sum", binder: "d", domain: divisors_n, body: totient_d }
        set identity to { kind: "equals", left: sum_expr, right: n_expr }

        set implication to { kind: "implies", premise: positive, conclusion: identity }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: implication }

        set steps to [ { kind: "tactic_step", tactic: "intro n hn", explanation: "Fix an arbitrary natural number n together with a proof hn that n is greater than 0." }, { kind: "tactic_step", tactic: "rw [← pairs_length n]", explanation: "Rewrite the divisor sum Nat.divisorSum Nat.totient n as the length of (pairs n), the list of reduced pairs (d, a) with d ∣ n, a < d, and Nat.Coprime (a + 1) d." }, { kind: "tactic_step", tactic: "rw [pairs_length_eq n hn]", explanation: "Apply the list bijection pairOf n / indexOf n between (pairs n) and List.range n; the inverse laws pairOf_indexOf and indexOf_pairOf show that (pairs n).length = n." } ]

        give back { kind: "theorem", name: "euler_totient", params: ["n : Nat", "hn : 0 < n"], statement: forall_n, proof_steps: steps }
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
