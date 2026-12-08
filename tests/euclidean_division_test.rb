// Tests for the Euclidean Division Algorithm component

test "euclidean division exports the existence statement"
    import EuclideanDivision as ed

    set thm to ed.get_theorem()
    expect thm.kind to be "theorem"
    expect thm.name to be "euclidean_division"
    expect thm.params[0] to be "a : Nat"
    expect thm.params[1] to be "b : Nat"
    expect is_list(thm.proof_steps) to be yes
    expect length(thm.proof_steps) to be 4
    expect thm.proof_steps[0].tactic to be "intro a b hb"
    expect contains(thm.proof_steps[1].tactic, "a / b") to be yes
    expect contains(thm.proof_steps[2].tactic, "Nat.div_add_mod") to be yes
    expect contains(thm.proof_steps[3].tactic, "Nat.mod_lt") to be yes

    set stmt to thm.statement
    expect stmt.kind to be "forall"
    expect stmt.param to be "a"
    expect stmt.type to be "Nat"
    expect stmt.body.kind to be "forall"
    expect stmt.body.param to be "b"
    expect stmt.body.type to be "Nat"

    set implication to stmt.body.body
    expect implication.kind to be "implies"
    expect implication.premise.kind to be "greater_than"
    expect implication.premise.left.name to be "b"
    expect implication.premise.right.name to be "0"

    set exists_q to implication.conclusion
    expect exists_q.kind to be "exists"
    expect exists_q.param to be "q"
    expect exists_q.type to be "Nat"
    set exists_r to exists_q.body
    expect exists_r.kind to be "exists"
    expect exists_r.param to be "r"
    expect exists_r.type to be "Nat"

    set both to exists_r.body
    expect both.kind to be "and"
    expect both.left.kind to be "equals"
    expect both.left.left.name to be "a"
    expect both.left.right.name to be "b * q + r"
    expect both.right.kind to be "greater_than"
    expect both.right.left.name to be "b"
    expect both.right.right.name to be "r"
end

test "euclidean division exposes the quotient and remainder witnesses"
    import EuclideanDivision as ed
    import Rean as rean

    set quotient to ed.get_quotient_witness()
    expect quotient.kind to be "var"
    expect quotient.name to be "a / b"

    set remainder to ed.get_remainder_witness()
    expect remainder.kind to be "var"
    expect remainder.name to be "a % b"

    set witness_decomposition to ed.get_witness_decomposition()
    expect witness_decomposition.kind to be "equals"
    expect witness_decomposition.left.name to be "a"
    expect witness_decomposition.right.name to be "b * (a / b) + a % b"
    expect rean.validate_ast(witness_decomposition).valid to be yes
end

test "euclidean division verifies its divisor and remainder invariants"
    import EuclideanDivision as ed

    set divisor to ed.get_divisor_nonzero_invariant()
    expect divisor.kind to be "greater_than"
    expect divisor.left.name to be "b"
    expect divisor.right.name to be "0"

    set bound to ed.get_remainder_bound_invariant()
    expect bound.kind to be "greater_than"
    expect bound.left.name to be "b"
    expect bound.right.name to be "r"

    set residual to ed.get_residual_invariant()
    expect residual.kind to be "greater_than"
    expect residual.left.name to be "b"
    expect residual.right.name to be "r"

    set both to ed.get_invariants()
    expect both.kind to be "and"
    expect both.left.kind to be "greater_than"
    expect both.right.kind to be "greater_than"

    set report to ed.verify_invariants()
    expect report.ok to be yes
    expect report.divisor_nonzero to be yes
    expect report.remainder_bound to be yes
    expect report.decomposition to be yes
    expect contains(report.reason, "divisor-nonzero") to be yes
    expect contains(report.reason, "remainder bound") to be yes
end

test "euclidean division translates to plain english"
    import Rean as rean
    import EuclideanDivision as ed

    set translation to rean.translate_theorem(ed.get_theorem())
    expect contains(translation, "euclidean_division") to be yes
    expect contains(translation, "for every natural number a") to be yes
    expect contains(translation, "for every natural number b") to be yes
    expect contains(translation, "if b is greater than 0") to be yes
    expect contains(translation, "there exists some natural number q") to be yes
    expect contains(translation, "there exists some natural number r") to be yes
    expect contains(translation, "a is equal to b * q + r") to be yes
    expect contains(translation, "b is greater than r") to be yes
end

test "euclidean division states quotient and remainder uniqueness"
    import EuclideanDivision as ed
    import Rean as rean

    set thm to ed.get_uniqueness_theorem()
    expect thm.kind to be "theorem"
    expect thm.name to be "euclidean_division_unique"
    expect thm.params[0] to be "a : Nat"
    expect thm.params[1] to be "b : Nat"
    expect thm.params[2] to be "q1 : Nat"
    expect thm.params[3] to be "r1 : Nat"
    expect thm.params[4] to be "q2 : Nat"
    expect thm.params[5] to be "r2 : Nat"
    expect length(thm.proof_steps) to be 8
    expect thm.proof_steps[0].tactic to be "intro a b q1 r1 q2 r2 hb h1 h2"
    expect contains(thm.proof_steps[3].tactic, "Nat.div_eq_of_lt_le") to be yes
    expect contains(thm.proof_steps[5].tactic, "Nat.div_add_mod") to be yes
    expect contains(thm.proof_steps[7].tactic, "hq1.trans hq2.symm") to be yes

    set stmt to thm.statement
    expect stmt.kind to be "forall"
    expect stmt.param to be "a"
    expect stmt.body.param to be "b"
    expect stmt.body.body.param to be "q1"
    expect stmt.body.body.body.param to be "r1"
    expect stmt.body.body.body.body.param to be "q2"
    expect stmt.body.body.body.body.body.param to be "r2"

    set implication to stmt.body.body.body.body.body.body
    expect implication.kind to be "implies"
    expect implication.premise.kind to be "greater_than"
    expect implication.premise.left.name to be "b"
    expect implication.premise.right.name to be "0"

    set h1_implication to implication.conclusion
    expect h1_implication.kind to be "implies"
    expect h1_implication.premise.kind to be "and"
    expect h1_implication.premise.left.right.name to be "b * q1 + r1"
    expect h1_implication.premise.right.right.name to be "r1"

    set h2_implication to h1_implication.conclusion
    expect h2_implication.kind to be "implies"
    expect h2_implication.premise.left.right.name to be "b * q2 + r2"
    expect h2_implication.premise.right.right.name to be "r2"

    set conclusion to h2_implication.conclusion
    expect conclusion.kind to be "and"
    expect conclusion.left.kind to be "equals"
    expect conclusion.left.left.name to be "q1"
    expect conclusion.left.right.name to be "q2"
    expect conclusion.right.left.name to be "r1"
    expect conclusion.right.right.name to be "r2"

    set translation to rean.translate_theorem(thm)
    expect contains(translation, "euclidean_division_unique") to be yes
    expect contains(translation, "q1 is equal to q2") to be yes
    expect contains(translation, "r1 is equal to r2") to be yes
end

test "euclidean division passes the soundness audit"
    import Rean as rean
    import EuclideanDivision as ed

    set report to rean.audit(ed.get_theorem())
    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "euclidean_division") to be yes
    expect contains(report.reason, "structural") to be yes

    set unique_report to rean.audit(ed.get_uniqueness_theorem())
    expect unique_report.sound to be yes
    expect contains(unique_report.reason, "euclidean_division_unique") to be yes
end

test "euclidean division proof walkthrough follows the witness construction"
    import Rean as rean
    import EuclideanDivision as ed

    set walk to rean.explain_proof(ed.get_theorem())
    expect contains(walk, "intro a b hb") to be yes
    expect contains(walk, "a / b, a % b") to be yes
    expect contains(walk, "Nat.div_add_mod") to be yes
    expect contains(walk, "Nat.mod_lt") to be yes
    expect contains(walk, "Q.E.D.") to be yes

    set unique_walk to rean.explain_proof(ed.get_uniqueness_theorem())
    expect contains(unique_walk, "rcases h1") to be yes
    expect contains(unique_walk, "rcases h2") to be yes
    expect contains(unique_walk, "Nat.div_eq_of_lt_le") to be yes
    expect contains(unique_walk, "Nat.div_add_mod") to be yes
    expect contains(unique_walk, "Q.E.D.") to be yes
end

test "euclidean division statements survive a JSON AST roundtrip"
    import Rean as rean
    import EuclideanDivision as ed

    set statement to ed.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)
    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.body.premise.left.name to be "b"
    expect restored.body.body.conclusion.body.body.right.right.name to be "r"

    set report to ed.verify_roundtrip()
    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text

    set unique_statement to ed.get_uniqueness_theorem().statement
    set unique_before to rean.serialize_ast(unique_statement)
    set unique_report to ed.verify_uniqueness_roundtrip()
    expect unique_report.ok to be yes
    expect unique_report.ast.kind to be "forall"
    expect rean.serialize_ast(unique_report.ast) to be unique_before

    expect rean.verify_roundtrip_ast(ed.get_statement()).ok to be yes
    expect rean.verify_roundtrip_ast(ed.get_uniqueness_statement()).ok to be yes
end
