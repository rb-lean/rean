// Canonical Theorem: Sum of the First n Squares
// Formal Lean 4 representation (self-contained core proof):
// def sumSq (n : Nat) : Nat :=
//   ((List.range n).map (fun i => (i + 1) ^ 2)).sum
//
// theorem sumSq_succ (n : Nat) :
//     sumSq (n + 1) = sumSq n + (n + 1) ^ 2
//
// theorem succ_polynomial_identity (n : Nat) :
//     n * (n + 1) * (2 * n + 1) + 6 * (n + 1) ^ 2
//       = (n + 1) * ((n + 1) + 1) * (2 * (n + 1) + 1)
//
// theorem sum_of_squares_formula (n : Nat) :
//     6 * sumSq n = n * (n + 1) * (2 * n + 1)
//
// theorem sum_of_squares_formula_div (n : Nat) :
//     sumSq n = n * (n + 1) * (2 * n + 1) / 6
//
// The proof is by induction on n.  The base case is the empty range sum.  The
// successor step peels the final square (n + 1)^2 off the sum with sumSq_succ,
// distributes the factor 6 with Nat.mul_add, applies the inductive hypothesis,
// and normalizes the remaining cubic polynomial with succ_polynomial_identity.
// In Mathlib that normalization is `ring_nf`; the Lean file uses the
// kernel-checked core normalizer `grind` so it can be checked by plain `lean`.
// The divided form follows from the multiplication form and positivity of 6
// via Nat.div_eq_of_eq_mul_right.  The Lean file is
// `lean/sum_of_squares_formula.lean`.

module SumOfSquaresFormula
    to get_sum_sq_definition()
        set index_plus_one to { kind: "var", name: "i + 1" }
        set exponent_two to { kind: "const", name: "2" }
        set square_term to { kind: "pow", base: index_plus_one, exponent: exponent_two }
        set range_n to { kind: "const", name: "range n" }
        give back { kind: "sum_range", binder: "i", domain: range_n, body: square_term }
    end

    to get_cubic_normal_form()
        give back { kind: "var", name: "2 * n ^ 3 + 9 * n ^ 2 + 13 * n + 6" }
    end

    to get_successor_polynomial_identity()
        set left_expr to { kind: "var", name: "n * (n + 1) * (2 * n + 1) + 6 * (n + 1) ^ 2" }
        set right_expr to { kind: "var", name: "(n + 1) * ((n + 1) + 1) * (2 * (n + 1) + 1)" }
        give back { kind: "equals", left: left_expr, right: right_expr }
    end

    // The left-hand side of the successor identity normalized to its expanded
    // cubic polynomial 2*n^3 + 9*n^2 + 13*n + 6.
    to get_successor_normalization()
        set left_expr to { kind: "var", name: "n * (n + 1) * (2 * n + 1) + 6 * (n + 1) ^ 2" }
        give back { kind: "equals", left: left_expr, right: get_cubic_normal_form() }
    end

    // The right-hand side of the successor identity normalized to the same
    // expanded cubic polynomial.
    to get_successor_rhs_normalization()
        set left_expr to { kind: "var", name: "(n + 1) * ((n + 1) + 1) * (2 * (n + 1) + 1)" }
        give back { kind: "equals", left: left_expr, right: get_cubic_normal_form() }
    end

    // The pair of cubic-polynomial normalization nodes that witness the
    // successor-step identity.
    to get_normalization_nodes()
        give back [ get_successor_normalization(), get_successor_rhs_normalization() ]
    end

    // Reusable finite-range-sum step exposed by the Lean development.
    to get_sum_sq_succ_lemma()
        give back { kind: "tactic_step", tactic: "rw [sumSq_succ]", explanation: "Peel the final square (n + 1)^2 off the finite range sum using sumSq_succ." }
    end

    // Reusable algebraic-normalization step exposed by the Lean development.
    to get_polynomial_normalization_lemma()
        give back { kind: "tactic_step", tactic: "ring_nf", explanation: "Normalize the successor polynomial n * (n + 1) * (2 * n + 1) + 6 * (n + 1)^2 to the common cubic 2 * n^3 + 9 * n^2 + 13 * n + 6; in the Mathlib-free Lean file this is the kernel-checked succ_polynomial_identity proved by grind." }
    end

    to get_lemmas()
        give back [ get_sum_sq_succ_lemma(), get_polynomial_normalization_lemma() ]
    end

    to get_theorem()
        set six_const to { kind: "const", name: "6" }
        set sum_expr to get_sum_sq_definition()
        set left_expr to { kind: "mul", left: six_const, right: sum_expr }
        set right_expr to { kind: "var", name: "n * (n + 1) * (2 * n + 1)" }
        set identity to { kind: "equals", left: left_expr, right: right_expr }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: identity }

        set steps to [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix an arbitrary natural number n." }, { kind: "tactic_step", tactic: "induction n with", explanation: "Proceed by induction on n; the base case n = 0 observes that the empty sum over range 0 is 0, so 6 * 0 = 0 * 1 * 1." }, { kind: "tactic_step", tactic: "rw [sumSq_succ]", explanation: "In the successor case peel the final square (n + 1)^2 off the sum, so sumSq (n + 1) = sumSq n + (n + 1)^2." }, { kind: "tactic_step", tactic: "rw [Nat.mul_add, ih]", explanation: "Distribute the factor 6 over the sum with Nat.mul_add, then replace 6 * sumSq n by n * (n + 1) * (2 * n + 1) using the inductive hypothesis." }, { kind: "tactic_step", tactic: "ring_nf", explanation: "Normalize both sides of the successor polynomial identity to the common cubic 2 * n^3 + 9 * n^2 + 13 * n + 6; this is succ_polynomial_identity, discharged in the Lean file by the kernel-checked grind normalizer." } ]

        give back { kind: "theorem", name: "sum_of_squares_formula", params: ["n : Nat"], statement: forall_n, proof_steps: steps }
    end

    to get_division_theorem()
        set left_expr to get_sum_sq_definition()
        set right_expr to { kind: "var", name: "n * (n + 1) * (2 * n + 1) / 6" }
        set identity to { kind: "equals", left: left_expr, right: right_expr }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: identity }

        set steps to [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix an arbitrary natural number n." }, { kind: "tactic_step", tactic: "have h : n * (n + 1) * (2 * n + 1) = 6 * sumSq n", explanation: "Take the symmetric form of the multiplication identity six_mul_sumSq." }, { kind: "tactic_step", tactic: "Nat.div_eq_of_eq_mul_right (by decide : 0 < 6) h", explanation: "Divide the cubic polynomial by the positive constant 6; Nat.div_eq_of_eq_mul_right gives n * (n + 1) * (2 * n + 1) / 6 = sumSq n." }, { kind: "tactic_step", tactic: "exact hdiv.symm", explanation: "Reverse the equality to obtain the divided formula sumSq n = n * (n + 1) * (2 * n + 1) / 6." } ]

        give back { kind: "theorem", name: "sum_of_squares_formula_div", params: ["n : Nat"], statement: forall_n, proof_steps: steps }
    end

    to get_statement()
        give back get_theorem().statement
    end

    to get_division_statement()
        give back get_division_theorem().statement
    end

    to verify_roundtrip()
        import Rean as rean
        try
            give back rean.verify_roundtrip_ast(get_theorem().statement)
        catch err
            give back { ok: no, reason: "AST round-trip failed: " + rean._sanitize_text(to_text(err)) }
        end
    end

    to verify_polynomial_roundtrip()
        import Rean as rean
        set nodes to get_normalization_nodes()

        set node_i to 0
        while node_i < length(nodes)
            set node_check to rean.validate_ast(nodes[node_i])
            if not node_check.valid then
                give back { ok: no, reason: "Cubic-polynomial normalization node failed validation before round-trip: " + node_check.error, nodes: [], text: "" }
            end
            set node_i to node_i + 1
        end

        set before_text to ""
        set restored to []
        try
            set before_text to json.stringify(nodes)
            if length(before_text) > 1048576 then
                give back { ok: no, reason: "Serialized cubic-polynomial nodes exceed the maximum size of 1 MiB.", nodes: [], text: "" }
            end
            set restored to json.parse(before_text)
        catch err
            give back { ok: no, reason: "Cubic-polynomial round-trip failed: " + rean._sanitize_text(to_text(err)), nodes: [], text: "" }
        end

        if not is_list(restored) then
            give back { ok: no, reason: "Cubic-polynomial round-trip did not restore a list of nodes.", nodes: [], text: before_text }
        end
        if not (length(restored) is length(nodes)) then
            give back { ok: no, reason: "Cubic-polynomial round-trip altered the number of nodes.", nodes: restored, text: before_text }
        end

        set restored_i to 0
        while restored_i < length(restored)
            set restored_check to rean.validate_ast(restored[restored_i])
            if not restored_check.valid then
                give back { ok: no, reason: "Round-tripped cubic-polynomial node failed validation: " + restored_check.error, nodes: restored, text: before_text }
            end
            set restored_i to restored_i + 1
        end

        set after_text to json.stringify(restored)
        if before_text is after_text then
            give back { ok: yes, reason: "Cubic-polynomial normalization nodes preserved their complete structure.", nodes: restored, text: before_text }
        end
        give back { ok: no, reason: "Cubic-polynomial normalization nodes were altered by the round-trip.", nodes: restored, text: before_text }
    end

    export all
end
