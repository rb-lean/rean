// Canonical Theorem: Euler's Theorem for Modular Exponentiation
//
// Lean 4 source: lean/euler_theorem.lean
//
// theorem euler_theorem (a n : Nat) (hcop : Nat.Coprime a n) (hn : 0 < n) :
//     Nat.ModEq n (a ^ Nat.totient n) 1
//
// The proof uses the reduced residue list
//
//     r = (List.range n).filter (fun k => Nat.Coprime (k + 1) n)
//
// whose length is Nat.totient n.  Multiplication by a maps the index k to
// (a * (k + 1)) % n - 1, and this map is a permutation of r because it is
// injective and lands again in r.  Multiplying the residue values therefore
// gives a ^ Nat.totient n * P = P (mod n), where P is the product of the
// reduced residues.  Since P is coprime to n, cancellation yields the claim.
//
// The Redblue predicate ModEq is written in mathematical order
// (left, right, modulus); the Lean source writes the modulus first.

module EulerTheorem
    to get_coprime_hypothesis()
        give back { kind: "predicate", name: "Coprime", args: ["a", "n"] }
    end

    to get_positivity_hypothesis()
        set n_var to { kind: "var", name: "n" }
        set zero_expr to { kind: "const", name: "0" }
        give back { kind: "greater_than", left: n_var, right: zero_expr }
    end

    to get_totient_exponent()
        set n_var to { kind: "var", name: "n" }
        give back { kind: "app", fn: { kind: "const", name: "Nat.totient" }, arg: n_var }
    end

    to get_modular_power()
        set a_var to { kind: "var", name: "a" }
        give back { kind: "pow", base: a_var, exponent: get_totient_exponent() }
    end

    to get_conclusion()
        set n_var to { kind: "var", name: "n" }
        set one_expr to { kind: "const", name: "1" }
        give back { kind: "predicate", name: "ModEq", args: [get_modular_power(), one_expr, n_var] }
    end

    to get_residue_list()
        set n_var to { kind: "var", name: "n" }
        give back { kind: "app", fn: { kind: "const", name: "reducedResidues" }, arg: n_var }
    end

    to get_theorem()
        set coprime to get_coprime_hypothesis()
        set positive to get_positivity_hypothesis()
        set conclusion to get_conclusion()

        set positive_implication to { kind: "implies", premise: positive, conclusion: conclusion }
        set main_implication to { kind: "implies", premise: coprime, conclusion: positive_implication }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: main_implication }
        set forall_a to { kind: "forall", param: "a", type: "Nat", body: forall_n }

        set steps to [ { kind: "tactic_step", tactic: "intro a n hcop hn", explanation: "Fix natural numbers a and n, the coprimality hypothesis Nat.Coprime a n, and the positivity hypothesis 0 < n." }, { kind: "tactic_step", tactic: "let r := reducedResidues n", explanation: "Define the reduced residue indices r as the elements of List.range n filtered by Nat.Coprime (k + 1) n; its length is Nat.totient n by definition." }, { kind: "tactic_step", tactic: "have hnd : r.Nodup := reducedResidues_nodup n", explanation: "The reduced residue list inherits duplicate-freeness from List.range n because it is a filter." }, { kind: "tactic_step", tactic: "let f : Nat → Nat := fun k => (a * (k + 1)) % n - 1", explanation: "Define multiplication by a on residue indices, storing the residue value (a * (k + 1)) % n as the shifted index value minus one." }, { kind: "tactic_step", tactic: "have hmem : ∀ k, k ∈ r → f k ∈ r := fun k hk => mulIndex_mem hcop hn1' hk", explanation: "Because a and k + 1 are both coprime to n, their product is coprime to n; its nonzero residue modulo n is again a reduced residue, so f maps r into r." }, { kind: "tactic_step", tactic: "have hinj : ∀ k, k ∈ r → ∀ l, l ∈ r → f k = f l → k = l := fun k hk l hl heq => mulIndex_inj hcop hn1' hk hl heq", explanation: "If two multiplied residues agree, the congruence a * (k + 1) = a * (l + 1) modulo n is cancelled using Nat.Coprime a n, and the bounds k, l < n force k = l." }, { kind: "tactic_step", tactic: "have hperm : (r.map f).Perm r := perm_of_nodup_subset_length hnd_img hnd hsub hlen", explanation: "An injective self-map of the finite duplicate-free list r is surjective, so mapping f over r is a permutation of r; this is multiplication by a permuting the reduced residues modulo n." }, { kind: "tactic_step", tactic: "have hpermResidues : (r.map (fun k => a * (k + 1) % n)).Perm (r.map (fun k => k + 1)) := hperm.map Nat.succ", explanation: "Applying the successor map turns the permutation of indices into a permutation of the actual residue values k + 1 and (a * (k + 1)) % n." }, { kind: "tactic_step", tactic: "have hprod : (r.map (fun k => a * (k + 1) % n)).prod = P", explanation: "The product of the permuted residue values equals P, the product of the original reduced residues, by List.Perm.prod_nat." }, { kind: "tactic_step", tactic: "have hfactor : (r.map (fun k => a * (k + 1))).prod = a ^ r.length * P", explanation: "Pull the constant a out of the list product once per factor; the exponent is the list length r.length, which is Nat.totient n, leaving the product P." }, { kind: "tactic_step", tactic: "have hP : (a ^ r.length * P) % n = P % n", explanation: "Each factor of the permuted product is congruent to the corresponding factor of a * (k + 1), so multiplying all residues gives a ^ Nat.totient n * P = P modulo n." }, { kind: "tactic_step", tactic: "have hPcop : Nat.Coprime P n := residueProduct_coprime n", explanation: "The product P of reduced residues is a product of numbers each coprime to n, hence P itself is coprime to n." }, { kind: "tactic_step", tactic: "have hcancel : a ^ r.length % n = 1 % n := mod_eq_of_mul_mod_eq_left hPcop hP'", explanation: "Cancel the common coprime factor P from both sides of a ^ r.length * P = P modulo n, using the coprime modular cancellation lemma." }, { kind: "tactic_step", tactic: "simpa [Nat.ModEq, Nat.totient, reducedResidues, r] using hcancel", explanation: "Identify r.length with Nat.totient n and unfold the ModEq predicate, concluding Nat.ModEq n (a ^ Nat.totient n) 1." } ]

        give back { kind: "theorem", name: "euler_theorem", params: ["a : Nat", "n : Nat", "hcop : Nat.Coprime a n", "hn : 0 < n"], statement: forall_a, proof_steps: steps }
    end

    to get_statement()
        give back get_theorem().statement
    end

    to verify_roundtrip()
        import Rean as rean
        try
            give back rean.verify_roundtrip_ast(get_theorem().statement)
        catch err
            give back { ok: no, reason: "AST round-trip failed: " + rean._sanitize_text(to_text(err)) }
        end
    end

    export all
end
