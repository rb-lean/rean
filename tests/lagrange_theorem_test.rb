// Tests for Lagrange's Subgroup Index Theorem component

test "lagrange theorem mirrors the Mathlib index identity"
    import LagrangeTheorem as lagrange

    set thm to lagrange.get_theorem()
    expect thm.name to be "lagrange_theorem"
    expect thm.params[0] to be "G : Type u"
    expect thm.params[1] to be "H : Subgroup G"

    set g_forall to thm.statement
    expect g_forall.kind to be "forall"
    expect g_forall.param to be "G"
    expect g_forall.type to be "Group"

    set h_forall to g_forall.body
    expect h_forall.kind to be "forall"
    expect h_forall.param to be "H"
    expect h_forall.type to be "Subgroup G"

    set identity to h_forall.body
    expect identity.kind to be "equals"
    expect identity.left.kind to be "var"
    expect identity.left.name to be "Nat.card H * H.index"
    expect identity.right.kind to be "var"
    expect identity.right.name to be "Nat.card G"
end

test "lagrange theorem translates to plain english"
    import Rean as rean
    import LagrangeTheorem as lagrange

    set thm to lagrange.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'lagrange_theorem': for every group G, for every subgroup H of G, Nat.card H * H.index is equal to Nat.card G holds"
end

test "lagrange theorem passes the soundness audit"
    import Rean as rean
    import LagrangeTheorem as lagrange

    set report to rean.audit(lagrange.get_theorem())

    expect report.sound to be yes
    expect contains(report.reason, "lagrange_theorem") to be yes
    expect report.kernel_verified to be no
    expect contains(report.reason, "structural") to be yes
end

test "lagrange proof walkthrough follows the coset partition argument"
    import Rean as rean
    import LagrangeTheorem as lagrange

    set walk to rean.explain_proof(lagrange.get_theorem())

    expect contains(walk, "intro G _ H") to be yes
    expect contains(walk, "Subgroup.index_eq_card") to be yes
    expect contains(walk, "Subgroup.card_mul_index") to be yes
    expect contains(walk, "left cosets") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "lagrange statement survives a JSON AST roundtrip"
    import Rean as rean
    import LagrangeTheorem as lagrange

    set statement to lagrange.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.kind to be "forall"
    expect restored.body.body.kind to be "equals"
    expect restored.body.body.left.name to be "Nat.card H * H.index"
    expect restored.body.body.right.name to be "Nat.card G"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "lagrange module exposes its own roundtrip verification"
    import LagrangeTheorem as lagrange

    set report to lagrange.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "G"
    expect contains(report.text, "\"lagrange_theorem\"") to be no
    expect contains(report.text, "\"forall\"") to be yes
end
