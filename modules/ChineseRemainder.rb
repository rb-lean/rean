// Canonical Theorem: The Chinese Remainder Theorem
// Formal Lean 4 / Mathlib representation:
// def Nat.chineseRemainder {m n : Nat} (co : n.Coprime m) (a b : Nat) :
//     { k : Nat // k ≡ a [MOD n] ∧ k ≡ b [MOD m] }
//
// Existential form translated by Rean:
// theorem chinese_remainder {m n a b : Nat} (h : n.Coprime m) :
//     ∃ x : Nat, x ≡ a [MOD n] ∧ x ≡ b [MOD m]

module ChineseRemainder
    to get_theorem()
        set coprime to { kind: "predicate", name: "Coprime", args: ["n", "m"] }
        set congruent_a to { kind: "predicate", name: "ModEq", args: ["x", "a", "n"] }
        set congruent_b to { kind: "predicate", name: "ModEq", args: ["x", "b", "m"] }
        set both_congruences to { kind: "and", left: congruent_a, right: congruent_b }
        set exists_x to { kind: "exists", param: "x", type: "Nat", body: both_congruences }

        set implication to { kind: "implies", premise: coprime, conclusion: exists_x }
        set forall_b to { kind: "forall", param: "b", type: "Nat", body: implication }
        set forall_a to { kind: "forall", param: "a", type: "Nat", body: forall_b }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: forall_a }
        set forall_m to { kind: "forall", param: "m", type: "Nat", body: forall_n }

        set steps to [ { kind: "tactic_step", tactic: "intro m n a b h", explanation: "Fix natural numbers m and n, arbitrary residues a and b, and a proof h that n and m are coprime." }, { kind: "tactic_step", tactic: "obtain ⟨x, hx⟩ := Nat.chineseRemainder h a b", explanation: "Invoke Mathlib's Chinese remainder construction, which returns a natural number x together with proofs of both congruences." }, { kind: "tactic_step", tactic: "exact ⟨x, hx⟩", explanation: "Package the constructed residue x and its two congruence proofs as the existential witness required by the statement." } ]

        give back { kind: "theorem", name: "chinese_remainder", params: ["m : Nat", "n : Nat", "a : Nat", "b : Nat", "h : n.Coprime m"], statement: forall_m, proof_steps: steps }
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
