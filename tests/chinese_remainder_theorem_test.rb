// Tests for the constructive Chinese Remainder Theorem component

test "chinese remainder theorem exports the existence statement"
    import ChineseRemainderTheorem as crt_thm

    set thm to crt_thm.get_theorem()
    expect thm.name to be "chinese_remainder_theorem"
    expect thm.params[0] to be "m : Nat"
    expect thm.params[1] to be "n : Nat"
    expect thm.params[2] to be "a : Nat"
    expect thm.params[3] to be "b : Nat"
    expect thm.params[4] to be "h : m.Coprime n"
    expect thm.kind to be "theorem"
    expect is_list(thm.proof_steps) to be yes
    expect length(thm.proof_steps) to be 10
    expect thm.proof_steps[0].kind to be "tactic_step"
    expect thm.proof_steps[0].tactic to be "intro m n a b h"
    expect thm.proof_steps[1].tactic to be "have hg : Nat.gcd m n = 1 := h"
    expect contains(thm.proof_steps[2].tactic, "by_cases hm0 : m = 0") to be yes
    expect contains(thm.proof_steps[3].tactic, "by_cases hn0 : n = 0") to be yes
    expect thm.proof_steps[4].tactic to be "obtain ⟨u, v, huv⟩ := bezout m n hg"
    expect thm.proof_steps[5].tactic to be "let X : Int := a * n * v + b * m * u"
    expect thm.proof_steps[6].tactic to be "let N : Nat := m * n"
    expect thm.proof_steps[7].tactic to be "refine ⟨crtWitness m n a b u v, ?_, ?_⟩"
    expect contains(thm.proof_steps[8].tactic, "X - a = m *") to be yes
    expect contains(thm.proof_steps[9].tactic, "X - b = n *") to be yes

    set step_index to 0
    while step_index < length(thm.proof_steps)
        expect thm.proof_steps[step_index].kind to be "tactic_step"
        set step_index to step_index + 1
    end

    set m_forall to thm.statement
    expect m_forall.kind to be "forall"
    expect m_forall.param to be "m"
    expect m_forall.type to be "Nat"

    set n_forall to m_forall.body
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"

    set a_forall to n_forall.body
    expect a_forall.kind to be "forall"
    expect a_forall.param to be "a"

    set b_forall to a_forall.body
    expect b_forall.kind to be "forall"
    expect b_forall.param to be "b"

    set implication to b_forall.body
    expect implication.kind to be "implies"
    expect implication.premise.kind to be "predicate"
    expect implication.premise.name to be "Coprime"
    expect implication.premise.args[0] to be "m"
    expect implication.premise.args[1] to be "n"

    set exists_x to implication.conclusion
    expect exists_x.kind to be "exists"
    expect exists_x.param to be "x"
    expect exists_x.type to be "Nat"

    set both_congruences to exists_x.body
    expect both_congruences.kind to be "and"
    expect both_congruences.left.kind to be "predicate"
    expect both_congruences.left.name to be "ModEq"
    expect both_congruences.left.args[0] to be "x"
    expect both_congruences.left.args[1] to be "a"
    expect both_congruences.left.args[2] to be "m"
    expect both_congruences.right.kind to be "predicate"
    expect both_congruences.right.name to be "ModEq"
    expect both_congruences.right.args[0] to be "x"
    expect both_congruences.right.args[1] to be "b"
    expect both_congruences.right.args[2] to be "n"
end

test "chinese remainder theorem exposes the Bezout witness construction"
    import ChineseRemainderTheorem as crt_thm

    set witness to crt_thm.get_witness()
    expect witness.kind to be "equals"
    expect witness.left.name to be "x"
    expect contains(witness.right.name, "a * n * v") to be yes
    expect contains(witness.right.name, "b * m * u") to be yes

    set reduced to crt_thm.get_reduced_witness()
    expect reduced.kind to be "equals"
    expect reduced.left.name to be "x"
    expect contains(reduced.right.name, "% (m * n)") to be yes

    set construction_steps to crt_thm.get_construction_steps()
    expect is_list(construction_steps) to be yes
    expect length(construction_steps) to be 4
    expect contains(construction_steps[0].tactic, "Nat.gcd m n") to be yes
    expect contains(construction_steps[1].tactic, "bezout m n") to be yes
    expect contains(construction_steps[1].explanation, "Bezout") to be yes
    expect contains(construction_steps[2].tactic, "a * n * v + b * m * u") to be yes
    expect contains(construction_steps[3].tactic, "X % (m * n)") to be yes

    set theorem_steps to crt_thm.get_theorem().proof_steps
    expect construction_steps[0].tactic to be theorem_steps[1].tactic
    expect construction_steps[1].tactic to be theorem_steps[4].tactic
    expect contains(theorem_steps[4].tactic, "hg") to be yes
end

test "chinese remainder theorem states uniqueness modulo m times n"
    import ChineseRemainderTheorem as crt_thm

    set thm to crt_thm.get_uniqueness_theorem()
    expect thm.name to be "chinese_remainder_theorem_unique"
    expect thm.params[0] to be "m : Nat"
    expect thm.params[1] to be "n : Nat"
    expect thm.params[2] to be "a : Nat"
    expect thm.params[3] to be "b : Nat"
    expect thm.params[4] to be "x : Nat"
    expect thm.params[5] to be "y : Nat"
    expect thm.params[6] to be "h : m.Coprime n"
    expect thm.params[7] to be "hx : x % m = a % m ∧ x % n = b % n"
    expect thm.params[8] to be "hy : y % m = a % m ∧ y % n = b % n"
    expect thm.kind to be "theorem"
    expect is_list(thm.proof_steps) to be yes
    expect length(thm.proof_steps) to be 14
    expect thm.proof_steps[0].tactic to be "intro m n a b x y h hx hy"
    expect thm.proof_steps[1].tactic to be "have hg : Nat.gcd m n = 1 := h"
    expect contains(thm.proof_steps[2].tactic, "hm_eq") to be yes
    expect contains(thm.proof_steps[3].tactic, "hn_eq") to be yes
    expect contains(thm.proof_steps[4].tactic, "hm_dvd") to be yes
    expect contains(thm.proof_steps[5].tactic, "hn_dvd") to be yes
    expect contains(thm.proof_steps[6].tactic, "obtain ⟨c, hc⟩") to be yes
    expect contains(thm.proof_steps[7].tactic, "obtain ⟨d, hd⟩") to be yes
    expect contains(thm.proof_steps[8].tactic, "bezout m n hg") to be yes
    expect contains(thm.proof_steps[9].tactic, "hprod") to be yes
    expect contains(thm.proof_steps[10].tactic, "have hint :") to be yes
    expect thm.proof_steps[11].tactic to be "apply Int.ofNat_inj.mp"
    expect contains(thm.proof_steps[12].tactic, "Int.natCast_emod") to be yes
    expect thm.proof_steps[13].tactic to be "exact hint"

    set m_forall to thm.statement
    expect m_forall.kind to be "forall"
    expect m_forall.param to be "m"

    set implication to m_forall.body.body.body.body.body.body
    expect implication.kind to be "implies"
    expect implication.premise.kind to be "predicate"
    expect implication.premise.name to be "Coprime"
    expect implication.premise.args[0] to be "m"
    expect implication.premise.args[1] to be "n"

    set hx_implication to implication.conclusion
    expect hx_implication.kind to be "implies"
    expect hx_implication.premise.kind to be "and"
    expect hx_implication.premise.left.name to be "ModEq"
    expect hx_implication.premise.left.args[0] to be "x"
    expect hx_implication.premise.left.args[1] to be "a"
    expect hx_implication.premise.left.args[2] to be "m"
    expect hx_implication.premise.right.name to be "ModEq"
    expect hx_implication.premise.right.args[0] to be "x"
    expect hx_implication.premise.right.args[1] to be "b"
    expect hx_implication.premise.right.args[2] to be "n"

    set hy_implication to hx_implication.conclusion
    expect hy_implication.kind to be "implies"
    expect hy_implication.premise.kind to be "and"
    expect hy_implication.premise.left.name to be "ModEq"
    expect hy_implication.premise.left.args[0] to be "y"
    expect hy_implication.premise.left.args[1] to be "a"
    expect hy_implication.premise.left.args[2] to be "m"
    expect hy_implication.premise.right.name to be "ModEq"
    expect hy_implication.premise.right.args[0] to be "y"
    expect hy_implication.premise.right.args[1] to be "b"
    expect hy_implication.premise.right.args[2] to be "n"

    set conclusion to hy_implication.conclusion
    expect conclusion.kind to be "equals"
    expect conclusion.left.kind to be "var"
    expect conclusion.left.name to be "x % (m * n)"
    expect conclusion.right.kind to be "var"
    expect conclusion.right.name to be "y % (m * n)"
end

test "chinese remainder theorem translates to plain english"
    import Rean as rean
    import ChineseRemainderTheorem as crt_thm

    set thm to crt_thm.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect contains(translation, "chinese_remainder_theorem") to be yes
    expect contains(translation, "for every natural number m") to be yes
    expect contains(translation, "for every natural number n") to be yes
    expect contains(translation, "m and n are coprime") to be yes
    expect contains(translation, "there exists some natural number x") to be yes
    expect contains(translation, "x is congruent to a modulo m") to be yes
    expect contains(translation, "x is congruent to b modulo n") to be yes

    set uniqueness_translation to rean.translate_theorem(crt_thm.get_uniqueness_theorem())
    expect contains(uniqueness_translation, "chinese_remainder_theorem_unique") to be yes
    expect contains(uniqueness_translation, "x % (m * n) is equal to y % (m * n)") to be yes
end

test "chinese remainder theorem passes the soundness audit"
    import Rean as rean
    import ChineseRemainderTheorem as crt_thm

    set report to rean.audit(crt_thm.get_theorem())
    expect report.sound to be yes
    expect contains(report.reason, "chinese_remainder_theorem") to be yes
    expect report.kernel_verified to be no
    expect contains(report.reason, "structural") to be yes

    set uniqueness_report to rean.audit(crt_thm.get_uniqueness_theorem())
    expect uniqueness_report.sound to be yes
    expect contains(uniqueness_report.reason, "chinese_remainder_theorem_unique") to be yes
end

test "chinese remainder proof walkthrough follows the Bezout construction"
    import Rean as rean
    import ChineseRemainderTheorem as crt_thm

    set walk to rean.explain_proof(crt_thm.get_theorem())

    expect contains(walk, "intro m n a b h") to be yes
    expect contains(walk, "have hg : Nat.gcd m n = 1 := h") to be yes
    expect contains(walk, "bezout m n hg") to be yes
    expect contains(walk, "a * n * v + b * m * u") to be yes
    expect contains(walk, "let N : Nat := m * n") to be yes
    expect contains(walk, "crtWitness m n a b u v") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "chinese remainder uniqueness walkthrough defines hint before using it"
    import Rean as rean
    import ChineseRemainderTheorem as crt_thm

    set walk to rean.explain_proof(crt_thm.get_uniqueness_theorem())

    expect contains(walk, "intro m n a b x y h hx hy") to be yes
    expect contains(walk, "have hg : Nat.gcd m n = 1 := h") to be yes
    expect contains(walk, "obtain ⟨c, hc⟩ := hm_dvd") to be yes
    expect contains(walk, "obtain ⟨d, hd⟩ := hn_dvd") to be yes
    expect contains(walk, "bezout m n hg") to be yes
    expect contains(walk, "have hint :") to be yes
    expect contains(walk, "exact hint") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "chinese remainder statement accessors mirror the theorem statements"
    import Rean as rean
    import ChineseRemainderTheorem as crt_thm

    set thm to crt_thm.get_theorem()
    set statement to crt_thm.get_statement()
    expect rean.serialize_ast(statement) to be rean.serialize_ast(thm.statement)
    expect statement.kind to be "forall"
    expect statement.param to be "m"
    expect statement.type to be "Nat"

    set unique to crt_thm.get_uniqueness_theorem()
    set unique_statement to crt_thm.get_uniqueness_statement()
    expect rean.serialize_ast(unique_statement) to be rean.serialize_ast(unique.statement)
    expect unique_statement.kind to be "forall"
    expect unique_statement.param to be "m"
    expect unique_statement.type to be "Nat"
end

test "chinese remainder statements survive JSON AST roundtrips"
    import Rean as rean
    import ChineseRemainderTheorem as crt_thm

    set statement to crt_thm.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.param to be "m"
    expect restored.body.body.body.body.conclusion.body.right.args[2] to be "n"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
    expect report.text to be before_text

    set uniqueness_statement to crt_thm.get_uniqueness_theorem().statement
    set uniqueness_before to rean.serialize_ast(uniqueness_statement)
    set uniqueness_report to rean.verify_roundtrip_ast(uniqueness_statement)
    expect uniqueness_report.ok to be yes
    expect uniqueness_report.ast.kind to be "forall"
    expect rean.serialize_ast(uniqueness_report.ast) to be uniqueness_before
    expect uniqueness_report.text to be uniqueness_before
end

test "chinese remainder module exposes its own roundtrip verification"
    import Rean as rean
    import ChineseRemainderTheorem as crt_thm

    set thm to crt_thm.get_theorem()
    set expected_text to rean.serialize_ast(thm.statement)
    set report to crt_thm.verify_roundtrip()
    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "m"
    expect report.text to be expected_text
    expect rean.serialize_ast(report.ast) to be expected_text
    expect contains(report.text, "\"chinese_remainder_theorem\"") to be no
    expect contains(report.text, "\"forall\"") to be yes

    set unique to crt_thm.get_uniqueness_theorem()
    set unique_expected_text to rean.serialize_ast(unique.statement)
    set uniqueness_report to crt_thm.verify_uniqueness_roundtrip()
    expect uniqueness_report.ok to be yes
    expect uniqueness_report.ast.kind to be "forall"
    expect uniqueness_report.ast.param to be "m"
    expect uniqueness_report.text to be unique_expected_text
    expect rean.serialize_ast(uniqueness_report.ast) to be unique_expected_text
end

test "chinese remainder module roundtrip helpers reject malformed core inputs"
    import Rean as rean

    set empty_report to rean.verify_roundtrip_ast(nothing)
    expect empty_report.ok to be no
    expect contains(empty_report.reason, "empty") to be yes

    set scalar_report to rean.verify_roundtrip_ast("not an AST node")
    expect scalar_report.ok to be no
    expect contains(scalar_report.reason, "not a record") to be yes

    set unknown_report to rean.verify_roundtrip_ast({ kind: "mod", left: { kind: "var", name: "x" }, right: { kind: "var", name: "m" } })
    expect unknown_report.ok to be no
    expect contains(unknown_report.reason, "Unrecognized AST node kind") to be yes

    set missing_body_report to rean.verify_roundtrip_ast({ kind: "forall", param: "m", type: "Nat" })
    expect missing_body_report.ok to be no
    expect contains(missing_body_report.reason, "missing body") to be yes
end

test "chinese remainder theorem validator rejects tampered and unsupported ASTs"
    import Rean as rean
    import ChineseRemainderTheorem as crt_thm

    set valid_statement to crt_thm.get_theorem().statement
    expect rean.validate_ast(valid_statement).valid to be yes

    set swapped_congruence to { kind: "predicate", name: "ModEq", args: ["x", "b", "n"] }
    expect rean.serialize_ast(swapped_congruence) to be rean.serialize_ast(crt_thm.get_right_congruence())
    set swapped_matches_left to rean.serialize_ast(swapped_congruence) is rean.serialize_ast(crt_thm.get_left_congruence())
    expect swapped_matches_left to be no

    set bad_statement to { kind: "forall", param: "m", type: "Nat", body: { kind: "exists", param: "x", type: "Nat", body: { kind: "mod", left: { kind: "var", name: "x" }, right: { kind: "var", name: "m" } } } }
    set bad_theorem to { kind: "theorem", name: "bad_chinese_remainder", params: ["m : Nat"], statement: bad_statement, proof_steps: [ { kind: "tactic_step", tactic: "rfl", explanation: "reflexivity" } ] }
    expect rean.validate_ast(bad_statement).valid to be no
    expect contains(rean.validate_ast(bad_statement).error, "Unrecognized AST node kind") to be yes
    expect rean.audit(bad_theorem).sound to be no

    set missing_right to { kind: "and", left: crt_thm.get_left_congruence() }
    expect rean.validate_ast(missing_right).valid to be no
    expect contains(rean.validate_ast(missing_right).error, "missing left or right operand") to be yes
end

test "chinese remainder core ASTs reject oversized and malformed children"
    import Rean as rean

    set shared_node to { kind: "var", name: "x" }
    set i to 0
    while i < 20
        set shared_node to { kind: "and", left: shared_node, right: shared_node }
        set i to i + 1
    end
    set translated to rean.translate(shared_node)
    expect contains(translated, "maximum AST node budget exceeded") to be yes

    set malformed_child to { kind: "implies", premise: { kind: "var", name: "x" }, conclusion: nothing }
    expect rean.validate_ast(malformed_child).valid to be no
    expect contains(rean.validate_ast(malformed_child).error, "Malformed implies node") to be yes
end

test "chinese remainder opaque mod and add names are documented as core-blocked"
    set ledger to files_read("docs/OUT_OF_SCOPE_FINDINGS_LEDGER.md")
    expect contains(ledger, "[BLOCKED_BY_CORE]") to be yes
    expect contains(ledger, "ChineseRemainderTheorem") to be yes
    expect contains(ledger, "add") to be yes
    expect contains(ledger, "mod") to be yes
end
