// Canonical Theorem: The Chinese Remainder Theorem (constructive form)
//
// Lean 4 source: lean/chinese_remainder_theorem.lean
//
// Existence, with the witness built from Bezout coefficients:
//
// theorem chinese_remainder_theorem {m n a b : Nat} (h : m.Coprime n) :
//     ∃ x : Nat, x % m = a % m ∧ x % n = b % n
//
// If `m * u + n * v = 1` is a Bezout identity, the witness is
//
//     X = a * n * v + b * m * u,      x = X % (m * n).
//
// Then `X - a = m * (b * u - a * u)` and `X - b = n * (a * v - b * v)`,
// which yields both congruences.  Uniqueness modulo `m * n` is stated and
// proved in `get_uniqueness_theorem()`: any two simultaneous solutions are
// equal modulo the product of the coprime moduli.

module ChineseRemainderTheorem
    to get_coprime_hypothesis()
        give back { kind: "predicate", name: "Coprime", args: ["m", "n"] }
    end

    to get_left_congruence()
        give back { kind: "predicate", name: "ModEq", args: ["x", "a", "m"] }
    end

    to get_right_congruence()
        give back { kind: "predicate", name: "ModEq", args: ["x", "b", "n"] }
    end

    to get_both_congruences()
        set left_congruence to get_left_congruence()
        set right_congruence to get_right_congruence()
        give back { kind: "and", left: left_congruence, right: right_congruence }
    end

    to get_witness()
        set x_var to { kind: "var", name: "x" }
        set bezout_witness to { kind: "var", name: "a * n * v + b * m * u" }
        give back { kind: "equals", left: x_var, right: bezout_witness }
    end

    to get_reduced_witness()
        set x_var to { kind: "var", name: "x" }
        set reduced to { kind: "const", name: "(a * n * v + b * m * u) % (m * n)" }
        give back { kind: "equals", left: x_var, right: reduced }
    end

    to get_construction_steps()
        give back [ { kind: "tactic_step", tactic: "have hg : Nat.gcd m n = 1 := h", explanation: "Read the coprimality hypothesis as the gcd equation needed by the Euclidean algorithm." }, { kind: "tactic_step", tactic: "obtain ⟨u, v, huv⟩ := bezout m n hg", explanation: "Run the Euclidean algorithm to obtain integer Bezout coefficients u and v with m * u + n * v = 1." }, { kind: "tactic_step", tactic: "let X : Int := a * n * v + b * m * u", explanation: "Combine the two residues with both Bezout coefficients to build the simultaneous witness X." }, { kind: "tactic_step", tactic: "let x : Nat := (X % (m * n)).toNat", explanation: "Reduce the integer witness modulo the product m * n so that it is a natural number." } ]
    end

    to get_theorem()
        set exists_x to { kind: "exists", param: "x", type: "Nat", body: get_both_congruences() }
        set implication to { kind: "implies", premise: get_coprime_hypothesis(), conclusion: exists_x }
        set forall_b to { kind: "forall", param: "b", type: "Nat", body: implication }
        set forall_a to { kind: "forall", param: "a", type: "Nat", body: forall_b }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: forall_a }
        set forall_m to { kind: "forall", param: "m", type: "Nat", body: forall_n }

        set steps to [ { kind: "tactic_step", tactic: "intro m n a b h", explanation: "Fix the coprime moduli m and n, the residues a and b, and the coprimality hypothesis h." }, { kind: "tactic_step", tactic: "have hg : Nat.gcd m n = 1 := h", explanation: "Read the coprimality hypothesis as the gcd equation needed by the Euclidean algorithm and the uniqueness argument." }, { kind: "tactic_step", tactic: "by_cases hm0 : m = 0", explanation: "Handle the degenerate case m = 0 separately, where coprimality forces n = 1." }, { kind: "tactic_step", tactic: "by_cases hn0 : n = 0", explanation: "Handle the degenerate case n = 0 separately, where coprimality forces m = 1." }, { kind: "tactic_step", tactic: "obtain ⟨u, v, huv⟩ := bezout m n hg", explanation: "Run the Euclidean algorithm to obtain integer Bezout coefficients u and v with m * u + n * v = 1." }, { kind: "tactic_step", tactic: "let X : Int := a * n * v + b * m * u", explanation: "Construct the simultaneous witness from both Bezout coefficients." }, { kind: "tactic_step", tactic: "let N : Nat := m * n", explanation: "Name the product of the coprime moduli, the modulus of the reduced witness." }, { kind: "tactic_step", tactic: "refine ⟨crtWitness m n a b u v, ?_, ?_⟩", explanation: "Reduce the witness modulo m * n and prove each congruence separately." }, { kind: "tactic_step", tactic: "have hXsub : X - a = m * (b * u - a * u) := by grind", explanation: "Rewrite X - a as a multiple of m using m * u + n * v = 1, giving the first congruence." }, { kind: "tactic_step", tactic: "have hXsub : X - b = n * (a * v - b * v) := by grind", explanation: "Rewrite X - b as a multiple of n using m * u + n * v = 1, giving the second congruence." } ]

        give back { kind: "theorem", name: "chinese_remainder_theorem", params: ["m : Nat", "n : Nat", "a : Nat", "b : Nat", "h : m.Coprime n"], statement: forall_m, proof_steps: steps }
    end

    to get_uniqueness_theorem()
        set coprime to get_coprime_hypothesis()
        set left_congruence_x to { kind: "predicate", name: "ModEq", args: ["x", "a", "m"] }
        set right_congruence_x to { kind: "predicate", name: "ModEq", args: ["x", "b", "n"] }
        set left_congruence_y to { kind: "predicate", name: "ModEq", args: ["y", "a", "m"] }
        set right_congruence_y to { kind: "predicate", name: "ModEq", args: ["y", "b", "n"] }
        set hx to { kind: "and", left: left_congruence_x, right: right_congruence_x }
        set hy to { kind: "and", left: left_congruence_y, right: right_congruence_y }

        set left_product to { kind: "var", name: "x % (m * n)" }
        set right_product to { kind: "var", name: "y % (m * n)" }
        set conclusion to { kind: "equals", left: left_product, right: right_product }
        set hy_implication to { kind: "implies", premise: hy, conclusion: conclusion }
        set hx_implication to { kind: "implies", premise: hx, conclusion: hy_implication }
        set implication to { kind: "implies", premise: coprime, conclusion: hx_implication }
        set forall_y to { kind: "forall", param: "y", type: "Nat", body: implication }
        set forall_x to { kind: "forall", param: "x", type: "Nat", body: forall_y }
        set forall_b to { kind: "forall", param: "b", type: "Nat", body: forall_x }
        set forall_a to { kind: "forall", param: "a", type: "Nat", body: forall_b }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: forall_a }
        set forall_m to { kind: "forall", param: "m", type: "Nat", body: forall_n }

        set steps to [ { kind: "tactic_step", tactic: "intro m n a b x y h hx hy", explanation: "Fix two simultaneous solutions x and y of the same residue pair." }, { kind: "tactic_step", tactic: "have hg : Nat.gcd m n = 1 := h", explanation: "Read the coprimality hypothesis as the gcd equation needed for Bezout." }, { kind: "tactic_step", tactic: "have hm_eq : (x : Int) % (m : Int) = (y : Int) % (m : Int)", explanation: "Both x and y reduce to a modulo m, so their integer remainders modulo m agree." }, { kind: "tactic_step", tactic: "have hn_eq : (x : Int) % (n : Int) = (y : Int) % (n : Int)", explanation: "Both x and y reduce to b modulo n, so their integer remainders modulo n agree." }, { kind: "tactic_step", tactic: "have hm_dvd : (m : Int) ∣ ((x : Int) - (y : Int))", explanation: "Equal remainders modulo m mean m divides the difference x - y." }, { kind: "tactic_step", tactic: "have hn_dvd : (n : Int) ∣ ((x : Int) - (y : Int))", explanation: "Equal remainders modulo n mean n divides the difference x - y." }, { kind: "tactic_step", tactic: "obtain ⟨c, hc⟩ := hm_dvd", explanation: "Extract the cofactor c witnessing that m divides x - y." }, { kind: "tactic_step", tactic: "obtain ⟨d, hd⟩ := hn_dvd", explanation: "Extract the cofactor d witnessing that n divides x - y." }, { kind: "tactic_step", tactic: "obtain ⟨u, v, huv⟩ := bezout m n hg", explanation: "Use the Euclidean algorithm to obtain Bezout coefficients u and v with m * u + n * v = 1." }, { kind: "tactic_step", tactic: "have hprod : ((m : Int) * (n : Int)) ∣ ((x : Int) - (y : Int))", explanation: "Combine m divides x - y and n divides x - y using Bezout and coprimality, so m * n divides x - y." }, { kind: "tactic_step", tactic: "have hint : (x : Int) % ((m : Int) * (n : Int)) = (y : Int) % ((m : Int) * (n : Int))", explanation: "Translate divisibility of the difference into equality of the integer remainders modulo m * n." }, { kind: "tactic_step", tactic: "apply Int.ofNat_inj.mp", explanation: "Reduce equality of natural numbers to equality of their integer casts." }, { kind: "tactic_step", tactic: "rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul]", explanation: "Push the natural-to-integer casts through the remainders and the product." }, { kind: "tactic_step", tactic: "exact hint", explanation: "Close the goal using the previously established remainder equality hint." } ]

        give back { kind: "theorem", name: "chinese_remainder_theorem_unique", params: ["m : Nat", "n : Nat", "a : Nat", "b : Nat", "x : Nat", "y : Nat", "h : m.Coprime n", "hx : x % m = a % m ∧ x % n = b % n", "hy : y % m = a % m ∧ y % n = b % n"], statement: forall_m, proof_steps: steps }
    end

    to get_statement()
        give back get_theorem().statement
    end

    to get_uniqueness_statement()
        give back get_uniqueness_theorem().statement
    end

    to verify_roundtrip()
        import Rean as rean
        give back rean.verify_roundtrip_ast(get_theorem().statement)
    end

    to verify_uniqueness_roundtrip()
        import Rean as rean
        give back rean.verify_roundtrip_ast(get_uniqueness_theorem().statement)
    end

    export all
end
