// Canonical Theorem: Sum of the First n Fibonacci Numbers
// Formal Lean 4 representation (self-contained core proof):
// def fib : Nat -> Nat
//   | 0 => 0
//   | 1 => 1
//   | n + 2 => fib (n + 1) + fib n
//
// def fibSum (n : Nat) : Nat := ((List.range n).map fib).sum
//
// theorem fibonacci_sum (n : Nat) : fibSum n = fib (n + 1) - 1
//
// The proof is by induction on n.  The base case n = 0 gives 0 = fib 1 - 1.
// The successor case uses fibSum_succ to peel off the final term fib n, applies
// the inductive hypothesis in the subtraction-free form fibSum n + 1 = fib (n+1),
// and closes with the recurrence fib (n + 2) = fib (n + 1) + fib n.  The
// auxiliary bound 1 <= fib (n + 2), together with its corollary
// 1 <= fib (n + 1), makes the truncated natural-number subtraction agree with
// the intended closed form.  The Lean file is `lean/fibonacci_sum.lean`.

module FibonacciSum
    to get_fib_definition()
        set fib_zero to { kind: "equals", left: { kind: "app", fn: { kind: "const", name: "fib" }, arg: { kind: "const", name: "0" } }, right: { kind: "const", name: "0" } }
        set fib_one to { kind: "equals", left: { kind: "app", fn: { kind: "const", name: "fib" }, arg: { kind: "const", name: "1" } }, right: { kind: "const", name: "1" } }
        set fib_step to { kind: "equals", left: { kind: "app", fn: { kind: "const", name: "fib" }, arg: { kind: "var", name: "n + 2" } }, right: { kind: "var", name: "fib (n + 1) + fib n" } }
        give back { sequence: "fib", equations: [fib_zero, fib_one, fib_step] }
    end

    to get_theorem()
        set fib_i to { kind: "var", name: "fib i" }
        set range_n to { kind: "const", name: "range n" }
        set sum_expr to { kind: "sum_range", binder: "i", domain: range_n, body: fib_i }
        set closed_form to { kind: "var", name: "fib (n + 1) - 1" }
        set identity to { kind: "equals", left: sum_expr, right: closed_form }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: identity }

        set steps to [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix an arbitrary natural number n." }, { kind: "tactic_step", tactic: "induction n with", explanation: "Proceed by induction on n. The base case n = 0 gives the empty sum 0 on the left and fib 1 - 1 = 1 - 1 = 0 on the right." }, { kind: "tactic_step", tactic: "rw [fibSum_succ]", explanation: "In the successor case peel the final term fib n off the list sum, so fibSum (n + 1) = fibSum n + fib n." }, { kind: "tactic_step", tactic: "rw [fibSum_add_one, fib_add_two]", explanation: "Add one to both sides with fibSum_add_one, then apply the Fibonacci recurrence fib (n + 2) = fib (n + 1) + fib n; this is exactly adding fib n to the inductive hypothesis." }, { kind: "tactic_step", tactic: "rw [fib_pos]", explanation: "Use the auxiliary lemma fib_add_two_ge_one (1 <= fib (n + 2)) and its corollary fib_pos (1 <= fib (n + 1)) to ensure the natural-number subtraction fib (n + 1) - 1 is the intended difference." }, { kind: "tactic_step", tactic: "omega", explanation: "Close the arithmetic goal over natural numbers by combining the subtraction-free identity fibSum n + 1 = fib (n + 1) with the positivity bound." } ]

        give back { kind: "theorem", name: "fibonacci_sum", params: ["n : Nat"], statement: forall_n, proof_steps: steps }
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
