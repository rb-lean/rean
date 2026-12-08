// Canonical Theorem: Legendre's Formula for the Prime Valuation of Factorials
// Formal Lean 4 representation (self-contained core proof):
// def padicVal (p m : Nat) : Nat :=
//   ((List.range m).map (fun k => if p ^ (k + 1) ∣ m then 1 else 0)).sum
//
// def factorialVal (p : Nat) : Nat -> Nat
//   | 0 => 0
//   | n + 1 => factorialVal p n + padicVal p (n + 1)
//
// def legendreSum (p n : Nat) : Nat :=
//   ((List.range n).map (fun k => n / p ^ (k + 1))).sum
//
// theorem legendre_formula (p n : Nat) (hp : Prime p) :
//     factorialVal p n = legendreSum p n
//
// The left-hand side of the translated statement is the faithful `factorial_val`
// AST node for `factorialVal p n`, which is the p-adic valuation of `n!` built
// from the per-factor valuation `padicVal`.  It deliberately does not claim a
// separate `padicVal p (Nat.factorial n)` bridge that the Lean file does not
// prove; the kernel-checked statement and the AST therefore agree exactly.
//
// The proof first establishes the `2 <= p` form as legendre_formula_of_two_le,
// then applies it to the primality hypothesis through legendre_formula.
//
// The proof is by induction on n.  For the successor step, `Nat.succ_div`
// rewrites each term `(n + 1) / p ^ (k + 1)` as
// `n / p ^ (k + 1) + (if p ^ (k + 1) ∣ n + 1 then 1 else 0)`.
// The extra term at `k = n` vanishes because `p ^ (n + 1) > n + 1`
// (`Nat.lt_pow_self`), and the remaining indicator sum is exactly
// `padicVal p (n + 1)`.  The Lean file is `lean/legendre_formula.lean`.
//
// The Mathlib counterpart is
// `padicValNat p (Nat.factorial n) = ∑ k ∈ Finset.range (n + 1), n / p ^ (k + 1)`,
// but the kernel proof here uses the self-contained list-sum definitions above.

module LegendreFormula
    to get_padic_valuation()
        set p_var to { kind: "var", name: "p" }
        set n_var to { kind: "var", name: "n" }
        give back { kind: "factorial_val", base: p_var, operand: n_var }
    end

    to get_factorial_valuation()
        give back get_padic_valuation()
    end

    to get_valuation_sum()
        set n_var to { kind: "var", name: "n" }
        set p_var to { kind: "var", name: "p" }
        set k_plus_one to { kind: "var", name: "k + 1" }
        set p_pow to { kind: "pow", base: p_var, exponent: k_plus_one }
        set quotient to { kind: "floor_div", numerator: n_var, denominator: p_pow }
        set range_n to { kind: "const", name: "range n" }
        give back { kind: "finset_sum", binder: "k", domain: range_n, body: quotient }
    end

    to get_theorem()
        set p_var to { kind: "var", name: "p" }
        set n_var to { kind: "var", name: "n" }
        set prime_p to { kind: "predicate", name: "Prime", args: [p_var] }
        set valuation to get_padic_valuation()
        set sum_expr to get_valuation_sum()
        set identity to { kind: "equals", left: valuation, right: sum_expr }
        set implication to { kind: "implies", premise: prime_p, conclusion: identity }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: implication }
        set forall_p to { kind: "forall", param: "p", type: "Nat", body: forall_n }

        set steps to [ { kind: "tactic_step", tactic: "intro p n hp", explanation: "Fix an arbitrary natural number p, an arbitrary natural number n, and a proof hp that p is prime." }, { kind: "tactic_step", tactic: "induction n with", explanation: "Proceed by induction on n. The base case n = 0 has both the factorial valuation and the empty truncated sum equal to zero." }, { kind: "tactic_step", tactic: "unfold factorialVal padicVal legendreSum", explanation: "Expose the recursive factorial valuation, the indicator count for padicVal, and the finite list sum for legendreSum." }, { kind: "tactic_step", tactic: "rw [List.range_succ, List.map_append, List.sum_append]", explanation: "Split the range at n so the new final index is separated from the preceding terms." }, { kind: "tactic_step", tactic: "simp [Nat.lt_pow_self, Nat.div_eq_of_lt]", explanation: "Show that the final floor term and the final divisibility indicator both vanish because p ^ (n + 1) > n + 1." }, { kind: "tactic_step", tactic: "rw [Nat.succ_div, sum_map_add]", explanation: "Use Nat.succ_div to rewrite (n + 1) / p ^ (k + 1) as n / p ^ (k + 1) plus the indicator of p ^ (k + 1) ∣ n + 1, then distribute the list sum over the pointwise addition." }, { kind: "tactic_step", tactic: "rw [ih, legendreSum_succ p n hp]", explanation: "Apply the inductive hypothesis and the inductive-step lemma legendreSum_succ, which identifies the indicator sum with padicVal p (n + 1)." }, { kind: "tactic_step", tactic: "omega", explanation: "Close the remaining arithmetic identity over the natural numbers." } ]

        give back { kind: "theorem", name: "legendre_formula", params: ["p : Nat", "n : Nat"], statement: forall_p, proof_steps: steps }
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
