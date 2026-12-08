// Tests for the primitive Pythagorean triples component

test "pythagorean triples theorem mirrors the parametrization statement"
    import PythagoreanTriples as pt

    set thm to pt.get_theorem()
    expect thm.name to be "pythagorean_triples"
    expect thm.params[0] to be "a : Nat"
    expect thm.params[1] to be "b : Nat"
    expect thm.params[2] to be "c : Nat"
    expect thm.params[3] to be "ha : 0 < a"
    expect thm.params[4] to be "hb : 0 < b"
    expect thm.params[5] to be "hc : 0 < c"
    expect thm.params[6] to be "hcop : Nat.Coprime a b"

    set a_forall to thm.statement
    expect a_forall.kind to be "forall"
    expect a_forall.param to be "a"
    expect a_forall.type to be "Nat"

    set b_forall to a_forall.body
    expect b_forall.kind to be "forall"
    expect b_forall.param to be "b"

    set c_forall to b_forall.body
    expect c_forall.kind to be "forall"
    expect c_forall.param to be "c"

    set ha_implies to c_forall.body
    expect ha_implies.kind to be "implies"
    expect ha_implies.premise.kind to be "greater_than"
    expect ha_implies.premise.left.name to be "a"
    expect ha_implies.premise.right.name to be "0"

    set hb_implies to ha_implies.conclusion
    expect hb_implies.premise.left.name to be "b"
    set hc_implies to hb_implies.conclusion
    expect hc_implies.premise.left.name to be "c"

    set hcop_implies to hc_implies.conclusion
    expect hcop_implies.premise.kind to be "predicate"
    expect hcop_implies.premise.name to be "Nat.Coprime"
    expect hcop_implies.premise.args[0].name to be "a"
    expect hcop_implies.premise.args[1].name to be "b"

    set biconditional to hcop_implies.conclusion
    expect biconditional.kind to be "and"
    expect biconditional.left.kind to be "implies"
    expect biconditional.left.premise.kind to be "equals"
    expect biconditional.left.conclusion.kind to be "exists"
    expect biconditional.right.kind to be "implies"
    expect biconditional.right.premise.kind to be "exists"
    expect biconditional.right.conclusion.kind to be "equals"

    set exists_m to biconditional.left.conclusion
    expect exists_m.param to be "m"
    expect exists_m.body.kind to be "exists"
    expect exists_m.body.param to be "n"

    set conditions to exists_m.body.body
    expect conditions.kind to be "and"
    expect conditions.right.kind to be "equals"
    expect conditions.right.left.name to be "c"
    expect conditions.right.right.name to be "m ^ 2 + n ^ 2"

    set odd_conditions to conditions.left
    expect odd_conditions.kind to be "and"
    expect odd_conditions.right.kind to be "predicate"
    expect odd_conditions.right.name to be "Odd"
    expect odd_conditions.right.args[0].name to be "m - n"

    set coprime_conditions to odd_conditions.left
    expect coprime_conditions.kind to be "and"
    expect coprime_conditions.right.kind to be "predicate"
    expect coprime_conditions.right.name to be "Nat.Coprime"
    expect coprime_conditions.right.args[0].name to be "m"
    expect coprime_conditions.right.args[1].name to be "n"

    set ordering_conditions to coprime_conditions.left
    expect ordering_conditions.kind to be "and"
    expect ordering_conditions.right.name to be "n < m"

    set legs to ordering_conditions.left
    expect legs.kind to be "or"
    expect legs.left.kind to be "and"
    expect legs.left.left.kind to be "equals"
    expect legs.left.left.left.name to be "a"
    expect legs.left.left.right.name to be "m ^ 2 - n ^ 2"
    expect legs.left.right.left.name to be "b"
    expect legs.left.right.right.name to be "2 * m * n"
    expect legs.right.kind to be "and"
    expect legs.right.left.kind to be "equals"
    expect legs.right.left.left.name to be "a"
    expect legs.right.left.right.name to be "2 * m * n"
    expect legs.right.right.kind to be "equals"
    expect legs.right.right.left.name to be "b"
    expect legs.right.right.right.name to be "m ^ 2 - n ^ 2"
end

test "pythagorean triples exposes the gcd, parity, and square-factor imports"
    import PythagoreanTriples as pt

    set imports to pt.get_imports()
    expect is_list(imports) to be yes
    expect length(imports) to be 7
    expect contains(imports[0], "Init.Data.Nat.Gcd") to be yes
    expect contains(imports[1], "Init.Data.Nat.Coprime") to be yes
    expect contains(imports[2], "Init.Grind") to be yes
    expect imports[3] to be "PythagoreanTriples.Even"
    expect imports[4] to be "PythagoreanTriples.Odd"
    expect imports[5] to be "Nat.mul_self_inj"
    expect imports[6] to be "Nat.Coprime.eq_one_of_dvd"
    expect pt.get_theorem().imports[6] to be "Nat.Coprime.eq_one_of_dvd"
end

test "pythagorean triples translates to plain english"
    import Rean as rean
    import PythagoreanTriples as pt

    set translation to rean.translate_theorem(pt.get_theorem())

    expect contains(translation, "pythagorean_triples") to be yes
    expect contains(translation, "for every natural number a") to be yes
    expect contains(translation, "for every natural number b") to be yes
    expect contains(translation, "for every natural number c") to be yes
    expect contains(translation, "a and b are coprime") to be yes
    expect contains(translation, "there exists some natural number m") to be yes
    expect contains(translation, "there exists some natural number n") to be yes
    expect contains(translation, "m - n is an odd integer") to be yes
    expect contains(translation, "are coprime") to be yes
    expect translation to be "Theorem 'pythagorean_triples': for every natural number a, for every natural number b, for every natural number c, if a is greater than 0, then if b is greater than 0, then if c is greater than 0, then if a and b are coprime, then both if a ^ 2 + b ^ 2 is equal to c ^ 2, then there exists some natural number m such that there exists some natural number n such that both both both both either both a is equal to m ^ 2 - n ^ 2 and b is equal to 2 * m * n or both a is equal to 2 * m * n and b is equal to m ^ 2 - n ^ 2 and n < m and m and n are coprime and m - n is an odd integer and c is equal to m ^ 2 + n ^ 2 and if there exists some natural number m such that there exists some natural number n such that both both both both either both a is equal to m ^ 2 - n ^ 2 and b is equal to 2 * m * n or both a is equal to 2 * m * n and b is equal to m ^ 2 - n ^ 2 and n < m and m and n are coprime and m - n is an odd integer and c is equal to m ^ 2 + n ^ 2, then a ^ 2 + b ^ 2 is equal to c ^ 2 holds"
end

test "pythagorean triples resists malformed, unicode, and injection inputs"
    import Rean as rean
    import PythagoreanTriples as pt

    expect rean.translate_theorem(nothing) to be "Theorem: unavailable"
    expect rean.explain_proof(nothing) to be "Proof Walkthrough: unavailable"

    set missing_statement to { kind: "theorem", name: "pythagorean_triples", params: pt.get_theorem().params, statement: nothing, proof_steps: pt.get_theorem().proof_steps }
    expect rean.audit(missing_statement).sound to be no

    set empty_name to rean.validate_ast({ kind: "var", name: "" })
    expect empty_name.valid to be no
    set malformed_and to rean.validate_ast({ kind: "and", left: rean.make_var("a"), right: nothing })
    expect malformed_and.valid to be no

    set long_name to ""
    set long_index to 0
    while long_index < 5000
        set long_name to long_name + "x"
        set long_index to long_index + 1
    end
    set oversized_name to rean.validate_ast({ kind: "var", name: long_name })
    expect oversized_name.valid to be no

    set unicode_text to rean.translate({ kind: "var", name: "x\u2028FAKE LOG" })
    expect contains(unicode_text, "\u2028") to be no
    expect contains(unicode_text, "FAKE LOG") to be yes

    set html_thm to { kind: "theorem", name: "pythagorean_triples", params: [], statement: { kind: "var", name: "<img src=x onerror=alert(1)>" }, proof_steps: [ { kind: "tactic_step", tactic: "<script>alert(1)</script>", explanation: "<b onmouseover=alert(2)>x</b>" } ] }
    set html_translation to rean.translate_theorem(html_thm)
    expect contains(html_translation, "<img") to be no
    expect contains(html_translation, "&lt;img") to be yes
    set html_walk to rean.explain_proof(html_thm)
    expect contains(html_walk, "<script") to be no
    expect contains(html_walk, "&lt;script") to be yes
    expect contains(html_walk, "<b ") to be no

    set bad_kind_thm to { kind: "theorem", name: "pythagorean_triples", params: [], statement: { kind: "bad\nFAKE LOG" }, proof_steps: [ { kind: "tactic_step", tactic: "rfl", explanation: "reflexivity" } ] }
    set bad_kind_audit to rean.audit(bad_kind_thm)
    expect bad_kind_audit.sound to be no
    expect contains(bad_kind_audit.reason, "\n") to be no
    expect contains(bad_kind_audit.reason, "Unrecognized AST node kind") to be yes
end

test "pythagorean triples passes the structural soundness audit"
    import Rean as rean
    import PythagoreanTriples as pt

    set report to rean.audit(pt.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "pythagorean_triples") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no
end

test "pythagorean triples proof walkthrough follows the parity and square argument"
    import Rean as rean
    import PythagoreanTriples as pt

    set walk to rean.explain_proof(pt.get_theorem())

    expect contains(walk, "constructor") to be yes
    expect contains(walk, "not_both_even") to be yes
    expect contains(walk, "not_both_odd") to be yes
    expect contains(walk, "even_or_odd") to be yes
    expect contains(walk, "coprime_mul_eq_sq") to be yes
    expect contains(walk, "Nat.mul_self_inj") to be yes
    expect contains(walk, "Nat.sub_add_cancel") to be yes
    expect contains(walk, "grind") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "pythagorean triples exposes reusable parity, gcd, and square-factor lemmas"
    import PythagoreanTriples as pt

    set lemmas to pt.get_lemmas()
    expect is_list(lemmas) to be yes
    expect length(lemmas) to be 4
    expect lemmas[0].kind to be "tactic_step"
    expect contains(lemmas[0].tactic, "even_or_odd") to be yes
    expect lemmas[1].kind to be "tactic_step"
    expect contains(lemmas[1].tactic, "Nat.mul_self_inj") to be yes
    expect lemmas[2].kind to be "tactic_step"
    expect contains(lemmas[2].tactic, "Nat.Coprime.eq_one_of_dvd") to be yes
    expect lemmas[3].kind to be "tactic_step"
    expect contains(lemmas[3].tactic, "Nat.sub_add_cancel") to be yes
end

test "pythagorean triples statement survives a JSON AST roundtrip"
    import Rean as rean
    import PythagoreanTriples as pt

    set statement to pt.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.param to be "a"
    expect restored.body.param to be "b"
    expect restored.body.body.param to be "c"
    expect pt.verify_roundtrip().ok to be yes
end
