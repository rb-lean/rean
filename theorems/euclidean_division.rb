// Canonical Theorem: The Euclidean Division Algorithm
// Formal Lean 4 representation (self-contained core proof):
//
// theorem euclidean_division (a b : Nat) (hb : 0 < b) :
//     ∃ q r : Nat, a = b * q + r ∧ r < b
//
// theorem euclidean_division_unique (a b q1 r1 q2 r2 : Nat) (hb : 0 < b)
//     (h1 : a = b * q1 + r1) (hr1 : r1 < b)
//     (h2 : a = b * q2 + r2) (hr2 : r2 < b) :
//     q1 = q2 ∧ r1 = r2
//
// The Lean proof takes q = a / b and r = a % b.  Existence is
// Nat.div_add_mod together with Nat.mod_lt.  Uniqueness uses
// Nat.div_eq_of_lt_le: the bounds q * b <= a < (q + 1) * b identify every
// quotient with a / b, and cancelling the common summand identifies every
// remainder with a % b.  The Lean file is `lean/euclidean_division.lean`.

module EuclideanDivision
    // The divisor-nonzero hypothesis: 0 < b.
    to get_divisor_nonzero_invariant()
        set divisor to { kind: "var", name: "b" }
        set zero to { kind: "const", name: "0" }
        give back { kind: "greater_than", left: divisor, right: zero }
    end

    // The remainder-bound invariant: r < b, encoded as b > r.
    to get_remainder_bound_invariant()
        set divisor to { kind: "var", name: "b" }
        set remainder to { kind: "var", name: "r" }
        give back { kind: "greater_than", left: divisor, right: remainder }
    end

    to get_divisor_nonzero()
        give back get_divisor_nonzero_invariant()
    end

    to get_remainder_bound()
        give back get_remainder_bound_invariant()
    end

    // Alias kept for callers that describe the bound as the residual invariant.
    to get_residual_invariant()
        give back get_remainder_bound_invariant()
    end

    // Both invariants together, in the order used by the theorem statement.
    to get_invariants()
        give back { kind: "and", left: get_divisor_nonzero_invariant(), right: get_remainder_bound_invariant() }
    end

    // The quotient witness produced by the Lean construction.
    to get_quotient_witness()
        give back { kind: "var", name: "a / b" }
    end

    to get_quotient()
        give back get_quotient_witness()
    end

    // The remainder witness produced by the Lean construction.
    to get_remainder_witness()
        give back { kind: "var", name: "a % b" }
    end

    to get_remainder()
        give back get_remainder_witness()
    end

    // The quotient/remainder decomposition a = b * q + r.
    to get_decomposition()
        set dividend to { kind: "var", name: "a" }
        set reconstructed to { kind: "var", name: "b * q + r" }
        give back { kind: "equals", left: dividend, right: reconstructed }
    end

    // The witness decomposition a = b * (a / b) + a % b.
    to get_witness_decomposition()
        set dividend to { kind: "var", name: "a" }
        set reconstructed to { kind: "var", name: "b * (a / b) + a % b" }
        give back { kind: "equals", left: dividend, right: reconstructed }
    end

    // Existence body: ∃ q, ∃ r, a = b * q + r ∧ b > r.
    to get_existence_body()
        set decomposition to get_decomposition()
        set bound to get_remainder_bound_invariant()
        set both to { kind: "and", left: decomposition, right: bound }
        set exists_r to { kind: "exists", param: "r", type: "Nat", body: both }
        give back { kind: "exists", param: "q", type: "Nat", body: exists_r }
    end

    to get_existence_steps()
        give back [ { kind: "tactic_step", tactic: "intro a b hb", explanation: "Fix natural numbers a and b together with a proof hb that the divisor b is positive." }, { kind: "tactic_step", tactic: "refine ⟨a / b, a % b, ?_, ?_⟩", explanation: "Choose the canonical quotient a / b and remainder a % b as the witnesses." }, { kind: "tactic_step", tactic: "exact (Nat.div_add_mod a b).symm", explanation: "Nat.div_add_mod states b * (a / b) + a % b = a, which is exactly the decomposition a = b * (a / b) + a % b." }, { kind: "tactic_step", tactic: "exact Nat.mod_lt a hb", explanation: "Nat.mod_lt uses the divisor-nonzero invariant hb : 0 < b to prove the remainder bound a % b < b." } ]
    end

    to get_existence_theorem()
        set premise to get_divisor_nonzero_invariant()
        set implication to { kind: "implies", premise: premise, conclusion: get_existence_body() }
        set forall_b to { kind: "forall", param: "b", type: "Nat", body: implication }
        set forall_a to { kind: "forall", param: "a", type: "Nat", body: forall_b }
        give back { kind: "theorem", name: "euclidean_division", params: ["a : Nat", "b : Nat"], statement: forall_a, proof_steps: get_existence_steps() }
    end

    to get_theorem()
        give back get_existence_theorem()
    end

    to get_division_theorem()
        give back get_existence_theorem()
    end

    // The first decomposition a = b * q1 + r1 together with r1 < b.
    to get_first_witness_conditions()
        set decomposition to { kind: "equals", left: { kind: "var", name: "a" }, right: { kind: "var", name: "b * q1 + r1" } }
        set bound to { kind: "greater_than", left: { kind: "var", name: "b" }, right: { kind: "var", name: "r1" } }
        give back { kind: "and", left: decomposition, right: bound }
    end

    // The second decomposition a = b * q2 + r2 together with r2 < b.
    to get_second_witness_conditions()
        set decomposition to { kind: "equals", left: { kind: "var", name: "a" }, right: { kind: "var", name: "b * q2 + r2" } }
        set bound to { kind: "greater_than", left: { kind: "var", name: "b" }, right: { kind: "var", name: "r2" } }
        give back { kind: "and", left: decomposition, right: bound }
    end

    // Uniqueness conclusion q1 = q2 ∧ r1 = r2.
    to get_uniqueness_conclusion()
        set quotient_equality to { kind: "equals", left: { kind: "var", name: "q1" }, right: { kind: "var", name: "q2" } }
        set remainder_equality to { kind: "equals", left: { kind: "var", name: "r1" }, right: { kind: "var", name: "r2" } }
        give back { kind: "and", left: quotient_equality, right: remainder_equality }
    end

    to get_uniqueness_steps()
        give back [ { kind: "tactic_step", tactic: "intro a b q1 r1 q2 r2 hb h1 h2", explanation: "Fix the dividend a, the positive divisor b, two candidate quotient/remainder pairs, and the two decomposition hypotheses." }, { kind: "tactic_step", tactic: "rcases h1 with ⟨h1eq, h1lt⟩", explanation: "Split the first hypothesis into its decomposition a = b * q1 + r1 and its remainder bound r1 < b." }, { kind: "tactic_step", tactic: "rcases h2 with ⟨h2eq, h2lt⟩", explanation: "Split the second hypothesis into its decomposition a = b * q2 + r2 and its remainder bound r2 < b." }, { kind: "tactic_step", tactic: "have hq1 : q1 = a / b := by apply Nat.div_eq_of_lt_le", explanation: "From q1 * b <= a < (q1 + 1) * b, Nat.div_eq_of_lt_le identifies the first quotient with a / b." }, { kind: "tactic_step", tactic: "have hq2 : q2 = a / b := by apply Nat.div_eq_of_lt_le", explanation: "From q2 * b <= a < (q2 + 1) * b, Nat.div_eq_of_lt_le identifies the second quotient with a / b." }, { kind: "tactic_step", tactic: "have hr1 : r1 = a % b := by rw [Nat.div_add_mod]", explanation: "Cancelling the common summand b * (a / b) from the two decompositions gives r1 = a % b." }, { kind: "tactic_step", tactic: "have hr2 : r2 = a % b := by rw [Nat.div_add_mod]", explanation: "Cancelling the common summand b * (a / b) from the two decompositions gives r2 = a % b." }, { kind: "tactic_step", tactic: "exact ⟨hq1.trans hq2.symm, hr1.trans hr2.symm⟩", explanation: "Combine the quotient and remainder equalities into the uniqueness conclusion q1 = q2 ∧ r1 = r2." } ]
    end

    to get_uniqueness_theorem()
        set conclusion to get_uniqueness_conclusion()
        set h2_implication to { kind: "implies", premise: get_second_witness_conditions(), conclusion: conclusion }
        set h1_implication to { kind: "implies", premise: get_first_witness_conditions(), conclusion: h2_implication }
        set implication to { kind: "implies", premise: get_divisor_nonzero_invariant(), conclusion: h1_implication }
        set forall_r2 to { kind: "forall", param: "r2", type: "Nat", body: implication }
        set forall_q2 to { kind: "forall", param: "q2", type: "Nat", body: forall_r2 }
        set forall_r1 to { kind: "forall", param: "r1", type: "Nat", body: forall_q2 }
        set forall_q1 to { kind: "forall", param: "q1", type: "Nat", body: forall_r1 }
        set forall_b to { kind: "forall", param: "b", type: "Nat", body: forall_q1 }
        set forall_a to { kind: "forall", param: "a", type: "Nat", body: forall_b }
        give back { kind: "theorem", name: "euclidean_division_unique", params: ["a : Nat", "b : Nat", "q1 : Nat", "r1 : Nat", "q2 : Nat", "r2 : Nat"], statement: forall_a, proof_steps: get_uniqueness_steps() }
    end

    to get_statement()
        give back get_theorem().statement
    end

    to get_unique_theorem()
        give back get_uniqueness_theorem()
    end

    to get_uniqueness_statement()
        give back get_uniqueness_theorem().statement
    end

    // Verify that the emitted existence statement carries both invariants:
    // the premise is 0 < b and the body constrains the remainder by b > r.
    to verify_invariants()
        import Rean as rean
        set statement to get_theorem().statement
        set statement_check to rean.validate_ast(statement)
        set divisor_ok to no
        set remainder_ok to no
        set decomposition_ok to no

        if statement.kind is "forall" and statement.param is "a" then
            if statement.body.kind is "forall" and statement.body.param is "b" then
                if statement.body.body.kind is "implies" then
                    set premise to statement.body.body.premise
                    if premise.kind is "greater_than" and premise.left.name is "b" and premise.right.name is "0" then
                        set divisor_ok to yes
                    end
                    set exists_q to statement.body.body.conclusion
                    if exists_q.kind is "exists" and exists_q.param is "q" then
                        set exists_r to exists_q.body
                        if exists_r.kind is "exists" and exists_r.param is "r" then
                            set both to exists_r.body
                            if both.kind is "and" then
                                set decomposition to both.left
                                set bound to both.right
                                if decomposition.kind is "equals" and decomposition.left.name is "a" and decomposition.right.name is "b * q + r" then
                                    set decomposition_ok to yes
                                end
                                if bound.kind is "greater_than" and bound.left.name is "b" and bound.right.name is "r" then
                                    set remainder_ok to yes
                                end
                            end
                        end
                    end
                end
            end
        end

        if statement_check.valid and divisor_ok and remainder_ok and decomposition_ok then
            give back { ok: yes, divisor_nonzero: divisor_ok, remainder_bound: remainder_ok, decomposition: decomposition_ok, reason: "The emitted AST preserves the divisor-nonzero premise 0 < b, the decomposition a = b * q + r, and the remainder bound r < b." }
        end
        give back { ok: no, divisor_nonzero: divisor_ok, remainder_bound: remainder_ok, decomposition: decomposition_ok, reason: "The emitted AST does not preserve the required Euclidean division invariants." }
    end

    to verify_roundtrip()
        import Rean as rean
        try
            give back rean.verify_roundtrip_ast(get_theorem().statement)
        catch err
            give back { ok: no, reason: "AST round-trip failed: " + rean._sanitize_text(to_text(err)) }
        end
    end

    to verify_uniqueness_roundtrip()
        import Rean as rean
        try
            give back rean.verify_roundtrip_ast(get_uniqueness_theorem().statement)
        catch err
            give back { ok: no, reason: "AST round-trip failed: " + rean._sanitize_text(to_text(err)) }
        end
    end

    export all
end
