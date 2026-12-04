// Canonical Theorem: The Finite Pigeonhole Principle
// Formal Lean 4 / Mathlib representation:
// theorem Fintype.exists_ne_map_eq_of_card_lt [Fintype alpha] [Fintype beta]
//     {f : alpha -> beta} (h : Fintype.card beta < Fintype.card alpha) :
//     exists x y : alpha, x != y and f x = f y
//
// Specialised finite form:
// theorem pigeonhole (n : Nat) (f : Fin (n + 1) -> Fin n) :
//     exists a b : Fin (n + 1), a != b and f a = f b

module Pigeonhole
    to get_theorem()
        set f_var to { kind: "var", name: "f" }
        set a_var to { kind: "var", name: "a" }
        set b_var to { kind: "var", name: "b" }

        set distinct to { kind: "not", operand: { kind: "equals", left: a_var, right: b_var } }
        set f_a to { kind: "app", fn: f_var, arg: a_var }
        set f_b to { kind: "app", fn: f_var, arg: b_var }
        set same_hole to { kind: "equals", left: f_a, right: f_b }
        set collision to { kind: "and", left: distinct, right: same_hole }

        set exists_b to { kind: "exists", param: "b", type: "Fin (n + 1)", body: collision }
        set exists_a to { kind: "exists", param: "a", type: "Fin (n + 1)", body: exists_b }
        set forall_f to { kind: "forall", param: "f", type: "Function (Fin (n + 1)) (Fin n)", body: exists_a }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: forall_f }

        set steps to [ { kind: "tactic_step", tactic: "intro n f", explanation: "Assume a natural number n of holes and an assignment f from n + 1 pigeons to n holes." }, { kind: "tactic_step", tactic: "by_contra h_no_collision", explanation: "Suppose for contradiction that no two distinct pigeons are assigned to the same hole." }, { kind: "tactic_step", tactic: "have h_inj : Function.Injective f := ...", explanation: "The negated collision statement means that f is injective on Fin (n + 1)." }, { kind: "tactic_step", tactic: "have h_card := Fintype.card_le_of_injective f h_inj", explanation: "Injectivity forces the cardinality of the domain to be at most the cardinality of the codomain, so n + 1 <= n." }, { kind: "tactic_step", tactic: "omega", explanation: "The arithmetic contradiction n + 1 <= n closes the goal, yielding two distinct pigeons with equal images." } ]

        give back { kind: "theorem", name: "pigeonhole", params: ["n : Nat", "f : Fin (n + 1) -> Fin n"], statement: forall_n, proof_steps: steps }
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
