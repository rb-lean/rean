// Canonical Theorem: Sum of the First n Odd Numbers
// Formal Lean 4 representation (self-contained core proof):
// theorem sum_odd_numbers (n : Nat) :
//     ((List.range n).map (fun i => 2 * i + 1)).sum = n ^ 2
//
// Equivalently, with the auxiliary definition sumOdd:
// theorem sum_odd_numbers (n : Nat) : sumOdd n = n ^ 2
//
// The proof is by induction on n.  The successor case uses sumOdd_succ to peel
// off the last odd number, applies the inductive hypothesis, then closes the
// arithmetic identity n^2 + (2*n + 1) = (n + 1)^2 with square_succ and ac_rfl.
// The Lean file is `lean/sum_odd_numbers.lean`.

module SumOddNumbers
    to get_theorem()
        set n_expr to { kind: "var", name: "n" }
        set odd_term to { kind: "var", name: "2 * i + 1" }
        set range_n to { kind: "const", name: "range n" }
        set sum_expr to { kind: "sum_range", binder: "i", domain: range_n, body: odd_term }
        set exponent to { kind: "const", name: "2" }
        set square_n to { kind: "pow", base: n_expr, exponent: exponent }
        set identity to { kind: "equals", left: sum_expr, right: square_n }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: identity }

        set steps to [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix an arbitrary natural number n." }, { kind: "tactic_step", tactic: "induction n with", explanation: "Proceed by induction on n; the base case observes that the empty sum over range 0 is 0, which equals 0 squared." }, { kind: "tactic_step", tactic: "rw [sumOdd_succ, ih]", explanation: "Peel the last odd number 2*n + 1 off the sum with sumOdd_succ, then replace the remaining sum with n squared by the inductive hypothesis." }, { kind: "tactic_step", tactic: "rw [show n ^ 2 = n * n from Nat.pow_two n, Nat.two_mul, square_succ]", explanation: "Expand the square and rewrite 2*n as n + n so that the goal becomes a pure addition identity." }, { kind: "tactic_step", tactic: "ac_rfl", explanation: "Close the rearranged addition identity n*n + n + n + 1 = n*n + n + n + 1 by associativity and commutativity of natural-number addition." } ]

        give back { kind: "theorem", name: "sum_odd_numbers", params: ["n : Nat"], statement: forall_n, proof_steps: steps }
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
