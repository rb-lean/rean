// Canonical Theorem: Finite Geometric Series Formula
// Formal Lean 4 representation (self-contained core proof):
// theorem geometric_series {R : Type} [CommRing R] (q : R) (n : Nat) :
//     (q - 1) * geomSum q n = q ^ n - 1
//
// The usual ratio form, for a field F and q != 1, is:
// theorem geometric_series_ratio_ne_one {F : Type} [Field F]
//     (q : F) (n : Nat) (hq : q != 1) :
//     geomSum q n = (q ^ n - 1) / (q - 1)
//
// Here geomSum q n is the finite range sum sum_{i=0}^{n-1} q^i.  The Lean proof
// is a telescoping induction on n.  The successor step peels off the final term
// with geomSum_succ (the mirror of Finset.sum_range_succ), distributes the
// factor (q - 1) over the sum with the mirror of Finset.mul_sum, applies the
// inductive hypothesis, rewrites (q - 1) * q^n as q^(n+1) - q^n with
// sub_one_mul_pow, and closes the ring rearrangement.  The ratio form divides by
// q - 1 using the field inverse law, corresponding to field_simp/ring.
// The Lean file is `lean/geometric_series.lean`.

module GeometricSeries
    to get_geometric_sum()
        set q_var to { kind: "var", name: "q" }
        set index_var to { kind: "var", name: "i" }
        set power_term to { kind: "pow", base: q_var, exponent: index_var }
        set range_n to { kind: "const", name: "range n" }
        give back { kind: "sum_range", binder: "i", domain: range_n, body: power_term }
    end

    to get_power_term()
        set q_var to { kind: "var", name: "q" }
        set n_var to { kind: "var", name: "n" }
        give back { kind: "pow", base: q_var, exponent: n_var }
    end

    // Reusable finite-range-sum step exposed by the Lean development.
    to get_sum_range_lemma()
        give back { kind: "tactic_step", tactic: "rw [geomSum_succ]", explanation: "Peel the final term q^n off the finite range sum using geomSum_succ." }
    end

    // Reusable power step exposed by the Lean development.
    to get_pow_succ_lemma()
        give back { kind: "tactic_step", tactic: "rw [pow_succ_reusable]", explanation: "Rewrite q^(n+1) as q^n * q using pow_succ_reusable." }
    end

    to get_lemmas()
        give back [ get_sum_range_lemma(), get_pow_succ_lemma() ]
    end

    to get_scaled_geometric_sum()
        set q_minus_one to { kind: "var", name: "q - 1" }
        set sum_expr to get_geometric_sum()
        give back { kind: "mul", left: q_minus_one, right: sum_expr }
    end

    to get_theorem()
        set left_expr to get_scaled_geometric_sum()
        set right_expr to { kind: "var", name: "q^n - 1" }
        set identity to { kind: "equals", left: left_expr, right: right_expr }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: identity }
        set forall_q to { kind: "forall", param: "q", type: "R", body: forall_n }

        set steps to [ { kind: "tactic_step", tactic: "intro q n", explanation: "Fix an element q of a commutative ring R and a natural number n." }, { kind: "tactic_step", tactic: "induction n with", explanation: "Proceed by induction on n." }, { kind: "tactic_step", tactic: "rw [geomSum, CR.mul_zero, CR.pow_zero]", explanation: "Base case: the empty range sum is zero, so (q - 1) * 0 = q^0 - 1." }, { kind: "tactic_step", tactic: "rw [CR.sub_eq_add_neg]", explanation: "Rewrite the subtraction in the base-case goal as addition of a negation." }, { kind: "tactic_step", tactic: "rw [CR.add_neg_cancel]", explanation: "Close the base case by cancelling the negated term." }, { kind: "tactic_step", tactic: "rw [geomSum, CR.mul_add, ih, sub_one_mul_pow]", explanation: "Successor case: peel off q^n, distribute (q - 1), apply the inductive hypothesis, and rewrite (q - 1) * q^n." }, { kind: "tactic_step", tactic: "exact sub_one_add_sub (q ^ n) (q ^ (n + 1))", explanation: "Close the rearranged telescoping identity (q^n - 1) + (q^(n+1) - q^n) = q^(n+1) - 1." } ]

        give back { kind: "theorem", name: "geometric_series", params: ["q : R", "n : Nat"], statement: forall_q, proof_steps: steps }
    end

    to get_main_theorem()
        give back get_theorem()
    end

    to get_ratio_theorem()
        set q_var to { kind: "var", name: "q" }
        set sum_expr to get_geometric_sum()
        set right_expr to { kind: "var", name: "(q^n - 1) / (q - 1)" }
        set identity to { kind: "equals", left: sum_expr, right: right_expr }
        set one_const to { kind: "const", name: "1" }
        set q_equals_one to { kind: "equals", left: q_var, right: one_const }
        set q_ne_one to { kind: "not", operand: q_equals_one }
        set guarded_identity to { kind: "implies", premise: q_ne_one, conclusion: identity }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: guarded_identity }
        set forall_q to { kind: "forall", param: "q", type: "F", body: forall_n }

        set steps to [ { kind: "tactic_step", tactic: "intro q n hq", explanation: "Fix a field element q, a natural number n, and a proof hq that q is not 1." }, { kind: "tactic_step", tactic: "apply geometric_series_ratio q n", explanation: "Reduce to the ratio form of the geometric series with hypothesis q - 1 != 0." }, { kind: "tactic_step", tactic: "intro h", explanation: "Suppose q - 1 = 0 to derive a contradiction with hq." }, { kind: "tactic_step", tactic: "have h1 : q - 1 + 1 = 0 + 1 := by rw [h]", explanation: "Add 1 to both sides of the assumed equality q - 1 = 0." }, { kind: "tactic_step", tactic: "rw [sub_add_cancel, FR.zero_add] at h1", explanation: "Simplify q - 1 + 1 to q and 0 + 1 to 1." }, { kind: "tactic_step", tactic: "exact h1", explanation: "The resulting equality q = 1 contradicts hq, so the ratio form holds." } ]

        give back { kind: "theorem", name: "geometric_series_ratio_ne_one", params: ["q : F", "n : Nat"], statement: forall_q, proof_steps: steps }
    end

    to get_statement()
        give back get_theorem().statement
    end

    to get_ratio_statement()
        give back get_ratio_theorem().statement
    end

    to verify_roundtrip()
        import Rean as rean
        give back rean.verify_roundtrip_ast(get_theorem().statement)
    end

    export all
end
