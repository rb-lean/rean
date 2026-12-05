// Canonical Theorem: The Cauchy-Schwarz Inequality
// Formal Lean 4 / Mathlib representation:
// theorem cauchy_schwarz (n : Nat) (a b : Fin n -> Real) :
//     (sum i, a i * b i)^2 <= (sum i, a i^2) * (sum i, b i^2)
//
// Mathlib lemma used by the kernel proof:
// Finset.sum_mul_sq_le_sq_mul_sq (s : Finset iota) (f g : iota -> Real) :
//     (sum i in s, f i * g i)^2 <= (sum i in s, f i^2) * (sum i in s, g i^2)

module CauchySchwarz
    to get_theorem()
        set left_expr to { kind: "var", name: "(sum over i in Fin n of a i * b i)^2" }
        set right_expr to { kind: "var", name: "(sum over i in Fin n of a i^2) * (sum over i in Fin n of b i^2)" }
        set inequality to { kind: "less_than_or_equal", left: left_expr, right: right_expr }

        set forall_b to { kind: "forall", param: "b", type: "Function (Fin n) Real", body: inequality }
        set forall_a to { kind: "forall", param: "a", type: "Function (Fin n) Real", body: forall_b }
        set forall_n to { kind: "forall", param: "n", type: "Nat", body: forall_a }

        set steps to [ { kind: "tactic_step", tactic: "intro n a b", explanation: "Fix an arbitrary natural number n and two real-valued sequences a and b indexed by Fin n." }, { kind: "tactic_step", tactic: "have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) a b", explanation: "Invoke Mathlib's finite-sum Cauchy-Schwarz lemma on the complete index set Fin n." }, { kind: "tactic_step", tactic: "simpa using hCS", explanation: "Simplify the complete finite sum notation to the squared inner-product inequality and discharge the goal." } ]

        give back { kind: "theorem", name: "cauchy_schwarz", params: ["n : Nat", "a : Fin n -> Real", "b : Fin n -> Real"], statement: forall_n, proof_steps: steps }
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
