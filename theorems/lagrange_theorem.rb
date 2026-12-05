// Canonical Theorem: Lagrange's Subgroup Index Theorem
// Formal Lean 4 / Mathlib representation:
// theorem lagrange_theorem {G : Type u} [Group G] (H : Subgroup G) :
//     Nat.card H * H.index = Nat.card G :=
//   Subgroup.card_mul_index H
//
// Mathlib results used by the kernel proof:
// Subgroup.card_mul_index (H : Subgroup G) : Nat.card H * H.index = Nat.card G
// Subgroup.index_eq_card (H : Subgroup G) : H.index = Nat.card (G ⧸ H)
// Subgroup.card_subgroup_dvd_card (H : Subgroup G) : Nat.card H ∣ Nat.card G

module LagrangeTheorem
    to get_theorem()
        set order_product to { kind: "var", name: "Nat.card H * H.index" }
        set group_order to { kind: "var", name: "Nat.card G" }

        set index_identity to { kind: "equals", left: order_product, right: group_order }

        set forall_h to { kind: "forall", param: "H", type: "Subgroup G", body: index_identity }
        set forall_g to { kind: "forall", param: "G", type: "Group", body: forall_h }

        set steps to [ { kind: "tactic_step", tactic: "intro G _ H", explanation: "Fix an arbitrary group G and an arbitrary subgroup H of G." }, { kind: "tactic_step", tactic: "have h_index : H.index = Nat.card (G ⧸ H) := Subgroup.index_eq_card H", explanation: "Identify the index H.index with the cardinality of the quotient G ⧸ H, the number of left cosets of H." }, { kind: "tactic_step", tactic: "exact Subgroup.card_mul_index H", explanation: "Apply Mathlib's Lagrange theorem: the left cosets of H partition G into H.index blocks, each of cardinality Nat.card H, so Nat.card H * H.index equals Nat.card G." } ]

        give back { kind: "theorem", name: "lagrange_theorem", params: ["G : Type u", "H : Subgroup G"], statement: forall_g, proof_steps: steps }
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
