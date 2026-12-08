// Canonical Theorem: The Chinese Remainder Theorem (Coprime Moduli)
//
// Lean 4 source: lean/chinese_remainder_coprime.lean
//
// Existence, with the witness built from Bezout coefficients:
//
// theorem chinese_remainder_coprime {m n a b : Nat} (h : m.Coprime n) :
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

module ChineseRemainderCoprime
    to get_imports()
        give back [ "Init.Data.Nat.Gcd", "Init.Data.Int.Gcd", "Init.Data.Int.DivMod.Lemmas", "Init.Omega", "Init.Grind", "Lean.Elab.Command" ]
    end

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

    to get_product_modulus()
        give back { kind: "var", name: "m * n" }
    end

    to get_bezout_identity()
        set left_side to { kind: "var", name: "m * u + n * v" }
        set right_side to { kind: "const", name: "1" }
        give back { kind: "equals", left: left_side, right: right_side }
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

        set steps to [ { kind: "tactic_step", tactic: "intro m n a b h", explanation: "Fix the coprime moduli m and n, the residues a and b, and the coprimality hypothesis h." }, { kind: "tactic_step", tactic: "have hg : Nat.gcd m n = 1 := h", explanation: "Read the coprimality hypothesis as the gcd equation needed by the Euclidean algorithm and the uniqueness argument." }, { kind: "tactic_step", tactic: "by_cases hm0 : m = 0", explanation: "Handle the degenerate case m = 0 separately, where coprimality forces n = 1." }, { kind: "tactic_step", tactic: "by_cases hn0 : n = 0", explanation: "Handle the degenerate case n = 0 separately, where coprimality forces m = 1." }, { kind: "tactic_step", tactic: "obtain ⟨u, v, huv⟩ := bezout m n hg", explanation: "Run the Euclidean algorithm to obtain integer Bezout coefficients u and v with m * u + n * v = 1." }, { kind: "tactic_step", tactic: "let X : Int := a * n * v + b * m * u", explanation: "Construct the simultaneous witness from both Bezout coefficients." }, { kind: "tactic_step", tactic: "let N : Nat := m * n", explanation: "Name the product of the coprime moduli, the modulus of the reduced witness." }, { kind: "tactic_step", tactic: "refine ⟨crtCoprimeWitness m n a b u v, ?_, ?_⟩", explanation: "Reduce the witness modulo m * n and prove each congruence separately." }, { kind: "tactic_step", tactic: "have hXsub : X - a = m * (b * u - a * u) := by grind", explanation: "Rewrite X - a as a multiple of m using m * u + n * v = 1, giving the first congruence." }, { kind: "tactic_step", tactic: "have hXsub : X - b = n * (a * v - b * v) := by grind", explanation: "Rewrite X - b as a multiple of n using m * u + n * v = 1, giving the second congruence." } ]

        give back { kind: "theorem", name: "chinese_remainder_coprime", params: ["m : Nat", "n : Nat", "a : Nat", "b : Nat", "h : m.Coprime n"], statement: forall_m, proof_steps: steps }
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

        give back { kind: "theorem", name: "chinese_remainder_coprime_unique", params: ["m : Nat", "n : Nat", "a : Nat", "b : Nat", "x : Nat", "y : Nat", "h : m.Coprime n", "hx : x % m = a % m ∧ x % n = b % n", "hy : y % m = a % m ∧ y % n = b % n"], statement: forall_m, proof_steps: steps }
    end

    to get_statement()
        give back get_theorem().statement
    end

    to get_uniqueness_statement()
        give back get_uniqueness_theorem().statement
    end

    to get_residues()
        give back [ { kind: "var", name: "a" }, { kind: "var", name: "b" } ]
    end

    // The largest integer that Redblue numbers represent exactly.  Arithmetic
    // beyond this bound silently loses precision because numbers are doubles.
    to _max_exact()
        give back 9007199254740991
    end

    to _is_integer(value)
        if not is_number(value) then
            give back no
        end
        if not (value is floor(value)) then
            give back no
        end
        give back yes
    end

    to _in_exact_range(value)
        if not _is_integer(value) then
            give back no
        end
        if abs(value) > _max_exact() then
            give back no
        end
        give back yes
    end

    to _gcd(a, b)
        set x to a
        set y to b
        if x < 0 then
            set x to -x
        end
        if y < 0 then
            set y to -y
        end
        while y > 0
            set r to x % y
            set x to y
            set y to r
        end
        give back x
    end

    to _witness_error(message)
        give back { ok: no, error: message, x: nothing, left_remainder: nothing, right_remainder: nothing, expected_left: nothing, expected_right: nothing, product: nothing }
    end

    // Any true integer result beyond `_max_exact()` rounds to a value at least
    // 2^53, so comparing the computed value against the bound detects overflow
    // without a division that could itself round.
    to _mul_exact(left, right)
        set value to left * right
        if abs(value) > _max_exact() then
            give back { ok: no, value: nothing, error: "Intermediate arithmetic exceeds the exact integer range (|value| > 2^53 - 1); big integers are unavailable in the Redblue core." }
        end
        give back { ok: yes, value: value, error: "" }
    end

    to _add_exact(left, right)
        set value to left + right
        if abs(value) > _max_exact() then
            give back { ok: no, value: nothing, error: "Intermediate arithmetic exceeds the exact integer range (|value| > 2^53 - 1); big integers are unavailable in the Redblue core." }
        end
        give back { ok: yes, value: value, error: "" }
    end

    // Redblue has no natural-number remainder for modulus zero.  Lean's Nat
    // defines `x % 0 = x`, so mirror that convention explicitly.
    to _mod_or_identity(value, modulus)
        if modulus is 0 then
            give back value
        end
        give back value % modulus
    end

    // Nonnegative remainder in [0, modulus).  Redblue's native `%` truncates
    // toward zero, so negative values need one correction step.
    to _mod_positive(value, modulus)
        if modulus is 0 then
            give back value
        end
        set _mod_positive_remainder to value % modulus
        if _mod_positive_remainder < 0 then
            set _mod_positive_remainder to _mod_positive_remainder + modulus
        end
        give back _mod_positive_remainder
    end

    // Overflow-safe modular addition.  When the direct sum could exceed the
    // exact range, subtract `modulus - right` instead of adding.
    to _add_mod(left, right, modulus)
        if modulus is 0 then
            give back left + right
        end
        set _add_mod_left to _mod_positive(left, modulus)
        set _add_mod_right to _mod_positive(right, modulus)
        if _add_mod_left >= modulus - _add_mod_right then
            give back _add_mod_left - (modulus - _add_mod_right)
        end
        give back _add_mod_left + _add_mod_right
    end

    // Overflow-safe modular multiplication by binary doubling.  Every partial
    // product is reduced with `_add_mod`, so no step exceeds the exact range
    // as long as `modulus <= 2^53 - 1`.
    to _mul_mod(left, right, modulus)
        if modulus is 0 then
            give back left * right
        end
        set _mul_mod_factor to _mod_positive(left, modulus)
        set _mul_mod_remaining to _mod_positive(right, modulus)
        set _mul_mod_result to 0
        set _mul_mod_addend to _mul_mod_factor
        while _mul_mod_remaining > 0
            if (_mul_mod_remaining % 2) is 1 then
                set _mul_mod_result to _add_mod(_mul_mod_result, _mul_mod_addend, modulus)
            end
            set _mul_mod_addend to _add_mod(_mul_mod_addend, _mul_mod_addend, modulus)
            set _mul_mod_remaining to floor(_mul_mod_remaining / 2)
        end
        give back _mul_mod_result
    end

    // Verify `m * u + n * v = 1` without ever forming an overflowing product.
    // Five pairwise-coprime 24-bit primes have a product larger than
    // `2 * (2^53 - 1)^2 + 1`, the largest possible absolute value of
    // `m * u + n * v - 1` for in-range inputs.  If the identity holds modulo
    // every prime, it therefore holds over the integers.
    to _bezout_holds_safe(m, n, u, v)
        set _bezout_moduli to [16777259, 16777289, 16777291, 16777331, 16777333]
        set _bezout_index to 0
        while _bezout_index < length(_bezout_moduli)
            set _bezout_prime to _bezout_moduli[_bezout_index]
            set _bezout_mu to _mul_mod(_mod_positive(m, _bezout_prime), _mod_positive(u, _bezout_prime), _bezout_prime)
            set _bezout_nv to _mul_mod(_mod_positive(n, _bezout_prime), _mod_positive(v, _bezout_prime), _bezout_prime)
            set _bezout_sum to _add_mod(_bezout_mu, _bezout_nv, _bezout_prime)
            set _bezout_residual to _add_mod(_bezout_sum, _bezout_prime - 1, _bezout_prime)
            if not (_bezout_residual is 0) then
                give back no
            end
            set _bezout_index to _bezout_index + 1
        end
        give back yes
    end

    // Evaluate the constructive witness from a Bezout identity and check both
    // congruences.  This is the executable Redblue counterpart of the Lean
    // witness `crtCoprimeWitness`, with the same preconditions made explicit:
    //   * m, n, a, b are nonnegative integers and u, v are integers;
    //   * m and n are coprime;
    //   * m * u + n * v = 1;
    //   * the product m * n fits the exact integer range; witness
    //     intermediates are reduced with overflow-safe modular arithmetic.
    // Valid degenerate inputs m = 0 or n = 0 are handled like the Lean proof
    // (coprimality then forces the other modulus to be 1).  Any violated
    // precondition returns a structured `{ ok: no, error: ... }` record rather
    // than raising or silently returning wrong mathematics.
    to check_witness(m, n, a, b, u, v)
        if not is_number(m) or not is_number(n) or not is_number(a) or not is_number(b) or not is_number(u) or not is_number(v) then
            give back _witness_error("All inputs must be numbers; nil, text, or other non-numeric values are rejected.")
        end
        if not _is_integer(m) or not _is_integer(n) or not _is_integer(a) or not _is_integer(b) or not _is_integer(u) or not _is_integer(v) then
            give back _witness_error("All inputs must be integers; fractional values are rejected.")
        end
        if m < 0 or n < 0 or a < 0 or b < 0 then
            give back _witness_error("The moduli m and n and the residues a and b must be nonnegative natural numbers.")
        end
        if not _in_exact_range(m) or not _in_exact_range(n) or not _in_exact_range(a) or not _in_exact_range(b) or not _in_exact_range(u) or not _in_exact_range(v) then
            give back _witness_error("An input exceeds the exact integer range (|value| > 2^53 - 1); big integers are unavailable in the Redblue core.")
        end
        if not (_gcd(m, n) is 1) then
            give back _witness_error("The moduli m and n must be coprime (gcd(m, n) = 1).")
        end

        set mu to _mul_exact(m, u)
        set nv to _mul_exact(n, v)
        set bezout_verified to no
        if mu.ok then
            if nv.ok then
                set bezout_sum to _add_exact(mu.value, nv.value)
                if bezout_sum.ok then
                    if bezout_sum.value is 1 then
                        set bezout_verified to yes
                    end
                end
            end
        end
        if not bezout_verified then
            if not _bezout_holds_safe(m, n, u, v) then
                give back _witness_error("The coefficients u and v must satisfy the Bezout identity m * u + n * v = 1.")
            end
        end

        set product_info to _mul_exact(m, n)
        if not product_info.ok then
            give back _witness_error(product_info.error)
        end
        set product to product_info.value

        set x to 0
        if m is 0 then
            set x to a
        else
            if n is 0 then
                set x to b
            else
                // Exact fast path when every intermediate fits.
                set exact_ok to no
                if mu.ok then
                    if nv.ok then
                        set a_nv to _mul_exact(a, nv.value)
                        if a_nv.ok then
                            set b_mu to _mul_exact(b, mu.value)
                            if b_mu.ok then
                                set total to _add_exact(a_nv.value, b_mu.value)
                                if total.ok then
                                    set x to _mod_positive(total.value, product)
                                    set exact_ok to yes
                                end
                            end
                        end
                    end
                end
                // Overflow-safe fallback: reduce every factor before
                // multiplying so valid instances whose raw intermediates
                // exceed 2^53 still produce the exact reduced witness.
                if not exact_ok then
                    set a_term to _mul_mod(_mod_positive(a, product), _mul_mod(_mod_positive(n, product), _mod_positive(v, product), product), product)
                    set b_term to _mul_mod(_mod_positive(b, product), _mul_mod(_mod_positive(m, product), _mod_positive(u, product), product), product)
                    set x to _add_mod(a_term, b_term, product)
                end
            end
        end

        set left_remainder to _mod_or_identity(x, m)
        set right_remainder to _mod_or_identity(x, n)
        set expected_left to _mod_or_identity(a, m)
        set expected_right to _mod_or_identity(b, n)
        set ok to no
        if left_remainder is expected_left then
            if right_remainder is expected_right then
                set ok to yes
            end
        end
        give back { ok: ok, error: "", x: x, left_remainder: left_remainder, right_remainder: right_remainder, expected_left: expected_left, expected_right: expected_right, product: product }
    end

    to get_worked_example()
        give back check_witness(3, 5, 2, 3, 2, -1)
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
