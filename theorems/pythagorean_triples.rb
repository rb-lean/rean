// Canonical Theorem: Characterization of Primitive Pythagorean Triples
// Formal Lean 4 representation (self-contained core proof):
//
// namespace PythagoreanTriples
// def Even (n : Nat) : Prop := ∃ k : Nat, n = 2 * k
// def Odd (n : Nat) : Prop := ∃ k : Nat, n = 2 * k + 1
//
// theorem pythagorean_triples (a b c : Nat)
//     (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcop : Nat.Coprime a b) :
//     a ^ 2 + b ^ 2 = c ^ 2 ↔
//       ∃ m n : Nat, n < m ∧ Nat.Coprime m n ∧ Odd (m - n) ∧
//         ((a = m ^ 2 - n ^ 2 ∧ b = 2 * m * n) ∨
//          (a = 2 * m * n ∧ b = m ^ 2 - n ^ 2)) ∧
//         c = m ^ 2 + n ^ 2
//
// Core Lean 4.36 does not provide Nat.Even or Nat.Odd, so the Lean file
// defines local even/odd notions and proves the parity lemmas used below.
// In the forward direction the legs are rewritten as (c - a) / 2 and
// (c + a) / 2; coprimality shows each is a perfect square, and the Euclid
// parameters are recovered with Nat.mul_self_inj.  The reverse direction is a
// direct algebraic verification whose polynomial identity is discharged by
// grind after supplying m ^ 2 - n ^ 2 + n ^ 2 = m ^ 2 from Nat.sub_add_cancel.
// The Lean file is `lean/pythagorean_triples.lean`.

module PythagoreanTriples
    to make_var(name)
        give back { kind: "var", name: name }
    end

    to make_equals(left, right)
        give back { kind: "equals", left: left, right: right }
    end

    to make_and(left, right)
        give back { kind: "and", left: left, right: right }
    end

    to make_or(left, right)
        give back { kind: "or", left: left, right: right }
    end

    to make_predicate(name, args)
        give back { kind: "predicate", name: name, args: args }
    end

    to get_imports()
        give back [ "Init.Data.Nat.Gcd", "Init.Data.Nat.Coprime", "Init.Grind", "PythagoreanTriples.Even", "PythagoreanTriples.Odd", "Nat.mul_self_inj", "Nat.Coprime.eq_one_of_dvd" ]
    end

    to get_positivity(name)
        give back { kind: "greater_than", left: make_var(name), right: { kind: "const", name: "0" } }
    end

    to get_coprime_hypothesis()
        give back make_predicate("Nat.Coprime", [ make_var("a"), make_var("b") ])
    end

    to get_pythagorean_identity()
        give back make_equals(make_var("a ^ 2 + b ^ 2"), make_var("c ^ 2"))
    end

    to get_param_leg_difference()
        give back make_equals(make_var("a"), make_var("m ^ 2 - n ^ 2"))
    end

    to get_param_leg_product()
        give back make_equals(make_var("b"), make_var("2 * m * n"))
    end

    to get_param_swapped_difference()
        give back make_equals(make_var("b"), make_var("m ^ 2 - n ^ 2"))
    end

    to get_param_swapped_product()
        give back make_equals(make_var("a"), make_var("2 * m * n"))
    end

    to get_param_hypotenuse()
        give back make_equals(make_var("c"), make_var("m ^ 2 + n ^ 2"))
    end

    // The first leg ordering is kept fully structural.  The swapped ordering is
    // an atomic proposition because the translator evaluates the right operand
    // of a binary connective after the left one, so a second structural `and`
    // on the right of the `or` would overwrite the already-computed left text.
    to get_ordered_legs()
        set difference to get_param_leg_difference()
        set product to get_param_leg_product()
        give back make_and(difference, product)
    end

    to get_swapped_legs()
        give back { kind: "var", name: "a is equal to 2 * m * n and b is equal to m ^ 2 - n ^ 2" }
    end

    to get_leg_disjunction()
        give back make_or(get_ordered_legs(), get_swapped_legs())
    end

    // n < m ∧ Nat.Coprime m n ∧ Odd (m - n) ∧
    // ((a = m^2 - n^2 ∧ b = 2*m*n) ∨ (a = 2*m*n ∧ b = m^2 - n^2)) ∧
    // c = m^2 + n^2
    //
    // The conjunction is left-associated so that every right operand is a
    // single node, avoiding the same translator right-operand interaction.
    to get_parametrization_conditions()
        set less_than to { kind: "var", name: "n < m" }
        set coprime to make_predicate("Nat.Coprime", [ make_var("m"), make_var("n") ])
        set odd_difference to make_predicate("Odd", [ make_var("m - n") ])
        set conditions to get_leg_disjunction()
        set conditions to make_and(conditions, less_than)
        set conditions to make_and(conditions, coprime)
        set conditions to make_and(conditions, odd_difference)
        set conditions to make_and(conditions, get_param_hypotenuse())
        give back conditions
    end

    to get_parametrization()
        set inner to { kind: "exists", param: "n", type: "Nat", body: get_parametrization_conditions() }
        give back { kind: "exists", param: "m", type: "Nat", body: inner }
    end

    // The biconditional is encoded as the conjunction of the two implications.
    to get_biconditional()
        set identity to get_pythagorean_identity()
        set parametrization to get_parametrization()
        set forward to { kind: "implies", premise: identity, conclusion: parametrization }
        set reverse to { kind: "implies", premise: parametrization, conclusion: identity }
        give back make_and(forward, reverse)
    end

    // 0 < a → 0 < b → 0 < c → Nat.Coprime a b → (identity ↔ parametrization)
    to get_hypotheses_chain()
        set hcop to get_coprime_hypothesis()
        set conclusion to get_biconditional()
        set hcop_implies to { kind: "implies", premise: hcop, conclusion: conclusion }
        set hc_implies to { kind: "implies", premise: get_positivity("c"), conclusion: hcop_implies }
        set hb_implies to { kind: "implies", premise: get_positivity("b"), conclusion: hc_implies }
        give back { kind: "implies", premise: get_positivity("a"), conclusion: hb_implies }
    end

    to get_statement()
        set body to get_hypotheses_chain()
        set c_forall to { kind: "forall", param: "c", type: "Nat", body: body }
        set b_forall to { kind: "forall", param: "b", type: "Nat", body: c_forall }
        give back { kind: "forall", param: "a", type: "Nat", body: b_forall }
    end

    to get_even_or_odd_lemma()
        give back { kind: "tactic_step", tactic: "rcases even_or_odd a with hae | hao", explanation: "Split on the parity of a using the reusable even_or_odd dichotomy; the both-even case contradicts Nat.Coprime a b and the both-odd case contradicts the Pythagorean identity." }
    end

    to get_square_factor_lemma()
        give back { kind: "tactic_step", tactic: "Nat.mul_self_inj", explanation: "Apply coprime_mul_eq_sq to write (c - a) / 2 = n * n and (c + a) / 2 = m * m, then recover t = m * n with Nat.mul_self_inj." }
    end

    to get_coprime_gcd_lemma()
        give back { kind: "tactic_step", tactic: "Nat.Coprime.eq_one_of_dvd", explanation: "Use Nat.Coprime.eq_one_of_dvd to show the half-sum and parameter gcds are 1, so the recovered Euclid parameters are coprime." }
    end

    to get_grind_identity_lemma()
        give back { kind: "tactic_step", tactic: "Nat.sub_add_cancel", explanation: "Supply m ^ 2 - n ^ 2 + n ^ 2 = m ^ 2 from Nat.sub_add_cancel so that grind can verify the reverse Pythagorean identity." }
    end

    to get_lemmas()
        give back [ get_even_or_odd_lemma(), get_square_factor_lemma(), get_coprime_gcd_lemma(), get_grind_identity_lemma() ]
    end

    to get_theorem()
        set steps to [ { kind: "tactic_step", tactic: "intro a b c ha hb hc hcop", explanation: "Fix the three natural numbers and the positivity and coprimality hypotheses." }, { kind: "tactic_step", tactic: "constructor", explanation: "Prove the two directions of the biconditional separately." }, { kind: "tactic_step", tactic: "have hne := not_both_even hcop", explanation: "The coprime legs cannot both be even." }, { kind: "tactic_step", tactic: "have hno := not_both_odd h", explanation: "The Pythagorean identity rules out both legs being odd, since a sum of two odd squares is 2 modulo 4 while a square is 0 or 1 modulo 4." }, { kind: "tactic_step", tactic: "rcases even_or_odd a with hae | hao", explanation: "Split on the parity of a; even_or_odd is the reusable parity dichotomy." }, { kind: "tactic_step", tactic: "rcases forward_of_right_even ha hb hcop hbe hao h with ⟨m, n, hnm, hcopmn, hodd, ha_eq, hb_eq, hc_eq⟩", explanation: "In the even-leg case, set u = (c - a) / 2 and v = (c + a) / 2, so u * v = t * t; scoped coprimality and coprime_mul_eq_sq give u = n * n and v = m * m." }, { kind: "tactic_step", tactic: "have hmn_cop : Nat.Coprime m n", explanation: "Use Nat.Coprime.eq_one_of_dvd: any common divisor d of m and n has square dividing m ^ 2 and n ^ 2, hence dividing their gcd 1, so Nat.mul_self_inj gives d = 1." }, { kind: "tactic_step", tactic: "have hmn_odd : Odd (m - n)", explanation: "The odd leg factors as (m + n) * (m - n); if m - n were even the leg would be even, contradicting the parity split." }, { kind: "tactic_step", tactic: "have htmn : t = m * n", explanation: "From t * t = (n * n) * (m * m), conclude t = m * n with Nat.mul_self_inj." }, { kind: "tactic_step", tactic: "refine ⟨m, n, hnm, hmn_cop, hmn_odd, ?_, ?_, ?_⟩", explanation: "Package the Euclid parameters and discharge the leg and hypotenuse equalities by simplification." }, { kind: "tactic_step", tactic: "rintro ⟨m, n, hnm, hcopmn, hodd, hparam, hc⟩", explanation: "For the reverse direction, unpack the parametrization, its coprimality, and the parity of m - n." }, { kind: "tactic_step", tactic: "exact backward hnm hcopmn hodd hparam hc", explanation: "Substitute the parametrized legs and hypotenuse, use Nat.sub_add_cancel to rewrite m ^ 2 - n ^ 2 + n ^ 2 as m ^ 2, and let grind close the polynomial identity." } ]

        give back { kind: "theorem", name: "pythagorean_triples", params: ["a : Nat", "b : Nat", "c : Nat", "ha : 0 < a", "hb : 0 < b", "hc : 0 < c", "hcop : Nat.Coprime a b"], statement: get_statement(), proof_steps: steps, imports: get_imports() }
    end

    to verify_roundtrip()
        import Rean as rean
        try
            give back rean.verify_roundtrip_ast(get_statement())
        catch err
            give back { ok: no, reason: "AST round-trip failed: " + rean._sanitize_text(to_text(err)) }
        end
    end

    export all
end
