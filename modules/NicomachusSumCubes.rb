// Canonical Theorem: Nicomachus's Theorem (Sum of Cubes)
// Formal Lean 4 representation (self-contained core proof):
// def triSum (n : Nat) : Nat := (List.range n).sum
// def cubeSum (n : Nat) : Nat := ((List.range n).map (fun i => i ^ 3)).sum
//
// theorem nicomachus_sum_cubes (n : Nat) : cubeSum n = triSum n ^ 2
//
// The proof is by induction on n.  The base case n = 0 is the empty sum.
// In the successor case the recurrences cubeSum_succ and triSum_succ peel off
// the final cube n^3 and the final natural number n, and the inductive
// hypothesis replaces cubeSum n by triSum n squared.  The auxiliary triangular
// relation double_triSum, the subtraction-free form of the closed form
// n * (n - 1) / 2, feeds nicomachus_step, which closes the remaining algebraic
// identity a^2 + n^3 = (a + n)^2 by the kernel-checked grind tactic.
// The Lean file is `lean/nicomachus_sum_cubes.lean`.

module NicomachusSumCubes
    to get_tri_sum()
        set range_n to { kind: "const", name: "range n" }
        set body_i to { kind: "var", name: "i" }
        give back { kind: "sum_range", binder: "i", domain: range_n, body: body_i }
    end

    to get_cube_sum()
        set range_n to { kind: "const", name: "range n" }
        set exponent_three to { kind: "const", name: "3" }
        set cube_i to { kind: "pow", base: { kind: "var", name: "i" }, exponent: exponent_three }
        give back { kind: "sum_range", binder: "i", domain: range_n, body: cube_i }
    end

    to get_theorem()
        set cube_sum to get_cube_sum()
        set tri_sum to get_tri_sum()
        set exponent_two to { kind: "const", name: "2" }
        set square_tri_sum to { kind: "pow", base: tri_sum, exponent: exponent_two }
        set identity to { kind: "equals", left: cube_sum, right: square_tri_sum }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: identity }

        set steps to [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix an arbitrary natural number n." }, { kind: "tactic_step", tactic: "induction n with", explanation: "Proceed by induction on n. The base case n = 0 observes that both the empty sum of cubes and the square of the empty triangular sum are 0." }, { kind: "tactic_step", tactic: "rw [cubeSum_succ, triSum_succ, ih]", explanation: "In the successor case peel the final cube n^3 off cubeSum and the final natural number n off triSum, then replace cubeSum n by triSum n squared using the inductive hypothesis." }, { kind: "tactic_step", tactic: "exact nicomachus_step (triSum n) n (double_triSum n)", explanation: "Supply the triangular relation 2 * triSum n = n * (n - 1), the subtraction-free closed form for the triangular number, to the algebraic step lemma." }, { kind: "tactic_step", tactic: "grind", explanation: "Close the remaining polynomial identity triSum n squared plus n cubed equals (triSum n + n) squared in the natural numbers." } ]

        give back { kind: "theorem", name: "nicomachus_sum_cubes", params: ["n : Nat"], statement: forall_n, proof_steps: steps }
    end

    to get_statement()
        give back get_theorem().statement
    end

    to get_closed_form()
        set lhs to { kind: "mul", left: { kind: "const", name: "2" }, right: get_tri_sum() }
        set rhs to { kind: "mul", left: { kind: "var", name: "n" }, right: { kind: "sub", left: { kind: "var", name: "n" }, right: { kind: "const", name: "1" } } }
        give back { kind: "equals", left: lhs, right: rhs }
    end

    to get_lemmas()
        set steps to [ { kind: "tactic_step", tactic: "triSum_succ", explanation: "The triangular sum satisfies triSum (n + 1) = triSum n + n." }, { kind: "tactic_step", tactic: "cubeSum_succ", explanation: "The cube sum satisfies cubeSum (n + 1) = cubeSum n + n^3." }, { kind: "tactic_step", tactic: "double_triSum_succ", explanation: "The shifted triangular closed form 2 * triSum (n + 1) = (n + 1) * n holds for every natural number n." }, { kind: "tactic_step", tactic: "double_triSum", explanation: "The subtraction-free closed form 2 * triSum n = n * (n - 1) holds for every natural number n." }, { kind: "tactic_step", tactic: "nicomachus_step", explanation: "Given 2 * a = n * (n - 1), the polynomial identity a squared plus n cubed equals (a + n) squared closes the inductive step." } ]
        give back steps
    end

    to verify_roundtrip()
        import Rean as rean
        give back rean.verify_roundtrip_ast(get_theorem().statement)
    end

    export all
end
