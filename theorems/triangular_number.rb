// Canonical Theorem: Gauss Sum Formula for Triangular Numbers
// Formal Lean 4 representation (self-contained core proof):
// def triSum (n : Nat) : Nat :=
//   ((List.range n).map (fun i => i + 1)).sum
//
// theorem triSum_succ (n : Nat) :
//     triSum (n + 1) = triSum n + (n + 1)
//
// theorem triangular_succ_identity (n : Nat) :
//     n * (n + 1) + 2 * (n + 1) = (n + 1) * ((n + 1) + 1)
//
// theorem triangular_number (n : Nat) :
//     2 * triSum n = n * (n + 1)
//
// theorem triangular_number_div (n : Nat) :
//     triSum n = n * (n + 1) / 2
//
// The proof is by induction on n.  The base case is the empty range sum.  The
// successor step peels the final summand n + 1 off the bounded sum with
// triSum_succ (the List.range/Nat.sum_range_succ-style rewrite), distributes
// the factor 2 with Nat.mul_add, applies the inductive hypothesis, and closes
// the remaining arithmetic identity with triangular_succ_identity.  The
// divided form follows from the multiplication form and positivity of 2 via
// Nat.div_eq_of_eq_mul_right.  The Lean file is
// `lean/triangular_number.lean`.

module TriangularNumber
    to get_triangular_sum_definition()
        set index_plus_one to { kind: "var", name: "i + 1" }
        set range_n to { kind: "const", name: "range n" }
        give back { kind: "sum_range", binder: "i", domain: range_n, body: index_plus_one }
    end

    to get_successor_identity()
        set left_expr to { kind: "var", name: "n * (n + 1) + 2 * (n + 1)" }
        set right_expr to { kind: "var", name: "(n + 1) * ((n + 1) + 1)" }
        give back { kind: "equals", left: left_expr, right: right_expr }
    end

    // Reusable finite-range-sum successor step exposed by the Lean development.
    to get_tri_sum_succ_lemma()
        give back { kind: "tactic_step", tactic: "rw [triSum_succ]", explanation: "Peel the final summand n + 1 off the bounded range sum using triSum_succ, the List.range/Nat.sum_range_succ-style successor rewrite, so triSum (n + 1) = triSum n + (n + 1)." }
    end

    // Reusable arithmetic identity exposed by the Lean development.
    to get_successor_identity_lemma()
        give back { kind: "tactic_step", tactic: "exact triangular_succ_identity n", explanation: "Close the successor arithmetic identity n * (n + 1) + 2 * (n + 1) = (n + 1) * ((n + 1) + 1), which the Lean file discharges with the kernel-checked grind normalizer." }
    end

    to get_lemmas()
        give back [ get_tri_sum_succ_lemma(), get_successor_identity_lemma() ]
    end

    to get_theorem()
        set two_const to { kind: "const", name: "2" }
        set sum_expr to get_triangular_sum_definition()
        set left_expr to { kind: "mul", left: two_const, right: sum_expr }
        set right_expr to { kind: "var", name: "n * (n + 1)" }
        set identity to { kind: "equals", left: left_expr, right: right_expr }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: identity }

        set steps to [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix an arbitrary natural number n." }, { kind: "tactic_step", tactic: "induction n with", explanation: "Proceed by induction on n; the base case n = 0 observes that the empty sum over range 0 is 0, so 2 * 0 = 0 * 1." }, { kind: "tactic_step", tactic: "rw [triSum_succ]", explanation: "In the successor case peel the final summand n + 1 off the bounded sum with triSum_succ, the List.range/Nat.sum_range_succ-style rewrite, so triSum (n + 1) = triSum n + (n + 1)." }, { kind: "tactic_step", tactic: "rw [Nat.mul_add, ih]", explanation: "Distribute the factor 2 over the sum with Nat.mul_add, then replace 2 * triSum n by n * (n + 1) using the inductive hypothesis." }, { kind: "tactic_step", tactic: "exact triangular_succ_identity n", explanation: "Close the remaining arithmetic identity n * (n + 1) + 2 * (n + 1) = (n + 1) * ((n + 1) + 1), which the Lean file discharges with the kernel-checked grind normalizer." } ]

        give back { kind: "theorem", name: "triangular_number", params: ["n : Nat"], statement: forall_n, proof_steps: steps }
    end

    to get_division_theorem()
        set sum_expr to get_triangular_sum_definition()
        set numerator to { kind: "var", name: "n * (n + 1)" }
        set denominator to { kind: "const", name: "2" }
        set right_expr to { kind: "floor_div", numerator: numerator, denominator: denominator }
        set identity to { kind: "equals", left: sum_expr, right: right_expr }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: identity }

        set steps to [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix an arbitrary natural number n." }, { kind: "tactic_step", tactic: "have h : n * (n + 1) = 2 * triSum n", explanation: "Take the symmetric form of the division-free identity two_mul_triSum." }, { kind: "tactic_step", tactic: "Nat.div_eq_of_eq_mul_right (by decide : 0 < 2) h", explanation: "Divide n * (n + 1) by the positive constant 2; Nat.div_eq_of_eq_mul_right gives n * (n + 1) / 2 = triSum n." }, { kind: "tactic_step", tactic: "exact hdiv.symm", explanation: "Reverse the equality to obtain triSum n = n * (n + 1) / 2." } ]

        give back { kind: "theorem", name: "triangular_number_div", params: ["n : Nat"], statement: forall_n, proof_steps: steps }
    end

    to get_statement()
        give back get_theorem().statement
    end

    to get_division_statement()
        give back get_division_theorem().statement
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

    to verify_division_roundtrip()
        give back _roundtrip(get_division_theorem().statement)
    end

    export all
end
