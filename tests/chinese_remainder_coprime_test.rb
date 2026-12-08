// Tests for the Chinese Remainder Theorem (Coprime Moduli) component

test "chinese remainder coprime exports the existence statement"
    import ChineseRemainderCoprime as crt_coprime

    set thm to crt_coprime.get_theorem()
    expect thm.name to be "chinese_remainder_coprime"
    expect thm.params[0] to be "m : Nat"
    expect thm.params[1] to be "n : Nat"
    expect thm.params[2] to be "a : Nat"
    expect thm.params[3] to be "b : Nat"
    expect thm.params[4] to be "h : m.Coprime n"
    expect thm.kind to be "theorem"
    expect is_list(thm.proof_steps) to be yes
    expect length(thm.proof_steps) to be 10
    expect thm.proof_steps[0].tactic to be "intro m n a b h"
    expect thm.proof_steps[1].tactic to be "have hg : Nat.gcd m n = 1 := h"
    expect contains(thm.proof_steps[2].tactic, "by_cases hm0 : m = 0") to be yes
    expect contains(thm.proof_steps[3].tactic, "by_cases hn0 : n = 0") to be yes
    expect thm.proof_steps[4].tactic to be "obtain ⟨u, v, huv⟩ := bezout m n hg"
    expect thm.proof_steps[5].tactic to be "let X : Int := a * n * v + b * m * u"
    expect thm.proof_steps[6].tactic to be "let N : Nat := m * n"
    expect thm.proof_steps[7].tactic to be "refine ⟨crtCoprimeWitness m n a b u v, ?_, ?_⟩"
    expect contains(thm.proof_steps[8].tactic, "X - a = m *") to be yes
    expect contains(thm.proof_steps[9].tactic, "X - b = n *") to be yes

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

test "chinese remainder coprime exposes the Bezout witness construction"
    import ChineseRemainderCoprime as crt_coprime

    set bezout to crt_coprime.get_bezout_identity()
    expect bezout.kind to be "equals"
    expect contains(bezout.left.name, "m * u + n * v") to be yes
    expect bezout.right.name to be "1"

    set witness to crt_coprime.get_witness()
    expect witness.kind to be "equals"
    expect witness.left.name to be "x"
    expect contains(witness.right.name, "a * n * v") to be yes
    expect contains(witness.right.name, "b * m * u") to be yes

    set reduced to crt_coprime.get_reduced_witness()
    expect reduced.kind to be "equals"
    expect reduced.left.name to be "x"
    expect contains(reduced.right.name, "% (m * n)") to be yes

    set construction_steps to crt_coprime.get_construction_steps()
    expect is_list(construction_steps) to be yes
    expect length(construction_steps) to be 4
    expect contains(construction_steps[0].tactic, "Nat.gcd m n") to be yes
    expect contains(construction_steps[1].tactic, "bezout m n") to be yes
    expect contains(construction_steps[2].tactic, "a * n * v + b * m * u") to be yes
    expect contains(construction_steps[3].tactic, "X % (m * n)") to be yes

    set imports to crt_coprime.get_imports()
    expect is_list(imports) to be yes
    expect length(imports) to be 6
    expect contains(imports[0], "Init.Data.Nat.Gcd") to be yes
    expect contains(imports[4], "Init.Grind") to be yes
    expect contains(imports[5], "Lean.Elab.Command") to be yes
end

test "chinese remainder coprime states uniqueness modulo m times n"
    import ChineseRemainderCoprime as crt_coprime

    set thm to crt_coprime.get_uniqueness_theorem()
    expect thm.name to be "chinese_remainder_coprime_unique"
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
    expect length(thm.proof_steps) to be 14
    expect thm.proof_steps[0].tactic to be "intro m n a b x y h hx hy"
    expect thm.proof_steps[1].tactic to be "have hg : Nat.gcd m n = 1 := h"
    expect contains(thm.proof_steps[9].tactic, "hprod") to be yes
    expect thm.proof_steps[13].tactic to be "exact hint"

    set conclusion to thm.statement.body.body.body.body.body.body.conclusion.conclusion.conclusion
    expect conclusion.kind to be "equals"
    expect conclusion.left.name to be "x % (m * n)"
    expect conclusion.right.name to be "y % (m * n)"
end

test "chinese remainder coprime check_witness produces a valid Redblue artifact"
    import ChineseRemainderCoprime as crt_coprime

    set checked to crt_coprime.check_witness(3, 5, 2, 3, 2, -1)
    expect checked.ok to be yes
    expect checked.x to be 8
    expect checked.product to be 15
    expect checked.left_remainder to be 2
    expect checked.right_remainder to be 3
    expect checked.expected_left to be 2
    expect checked.expected_right to be 3

    set worked to crt_coprime.get_worked_example()
    expect worked.ok to be yes
    expect worked.x to be 8
    expect worked.product to be 15

    set second to crt_coprime.check_witness(4, 9, 1, 7, -2, 1)
    expect second.ok to be yes
    expect second.x to be 25
    expect second.left_remainder to be 1
    expect second.right_remainder to be 7
end

test "chinese remainder coprime check_witness hardens degenerate and malformed inputs"
    import ChineseRemainderCoprime as crt_coprime

    // Degenerate moduli accepted by the Lean theorem: m = 0 forces n = 1.
    set zero_m to crt_coprime.check_witness(0, 1, 5, 7, 0, 1)
    expect zero_m.ok to be yes
    expect zero_m.x to be 5
    expect zero_m.product to be 0
    expect zero_m.left_remainder to be 5
    expect zero_m.right_remainder to be 0

    // The symmetric degenerate case n = 0 forces m = 1.
    set zero_n to crt_coprime.check_witness(1, 0, 5, 7, 1, 0)
    expect zero_n.ok to be yes
    expect zero_n.x to be 7
    expect zero_n.product to be 0
    expect zero_n.left_remainder to be 0
    expect zero_n.right_remainder to be 7

    // Non-coprime moduli are rejected instead of being mislabeled valid.
    set non_coprime to crt_coprime.check_witness(2, 4, 0, 0, 0, 0)
    expect non_coprime.ok to be no
    expect contains(non_coprime.error, "coprime") to be yes
    expect non_coprime.x is nothing to be yes

    // Coprime moduli with bogus Bezout coefficients are rejected.
    set non_bezout to crt_coprime.check_witness(3, 5, 2, 3, 0, 0)
    expect non_bezout.ok to be no
    expect contains(non_bezout.error, "Bezout") to be yes
    expect non_bezout.product is nothing to be yes

    // A valid instance whose witness/product exceeds 2^53 must not return a
    // silently truncated result.
    set too_large to crt_coprime.check_witness(1000000007, 1000000009, 1, 1, 500000004, -500000003)
    expect too_large.ok to be no
    expect contains(too_large.error, "exact integer range") to be yes
    expect too_large.x is nothing to be yes

    // The exact boundary 2^53 - 1 is still accepted.
    set boundary to crt_coprime.check_witness(9007199254740991, 1, 5, 7, 0, 1)
    expect boundary.ok to be yes
    expect boundary.x to be 5
    expect boundary.product to be 9007199254740991

    // Even when raw intermediates exceed 2^53, the reduced witness is exact
    // whenever the product itself fits: 3*2 + 5*(-1) = 1 and 13 mod 3 = 1,
    // 13 mod 5 = 3.
    set large_intermediate to crt_coprime.check_witness(3, 5, 9007199254740991, 3, 2, -1)
    expect large_intermediate.ok to be yes
    expect large_intermediate.error to be ""
    expect large_intermediate.x to be 13
    expect large_intermediate.product to be 15
    expect large_intermediate.left_remainder to be 1
    expect large_intermediate.right_remainder to be 3
    expect large_intermediate.expected_left to be 1
    expect large_intermediate.expected_right to be 3

    // The modular fallback also works when the Bezout coefficients themselves
    // push the raw products past the exact range but the identity is valid.
    set large_coefficients to crt_coprime.check_witness(3, 5, 2, 3, 9007199254740987, -5404319552844592)
    expect large_coefficients.ok to be yes
    expect large_coefficients.x to be 8
    expect large_coefficients.product to be 15

    // Bogus coefficients that are too large for exact arithmetic are still
    // rejected by the overflow-safe Bezout verification.
    set bad_large_coefficients to crt_coprime.check_witness(3, 5, 2, 3, 9007199254740987, -5404319552844593)
    expect bad_large_coefficients.ok to be no
    expect contains(bad_large_coefficients.error, "Bezout") to be yes
    expect bad_large_coefficients.x is nothing to be yes

    // Malformed input never raises: it returns a structured error record.
    set text_input to crt_coprime.check_witness("3", 5, 2, 3, 2, -1)
    expect text_input.ok to be no
    expect contains(text_input.error, "numbers") to be yes
    expect text_input.x is nothing to be yes

    set nil_input to crt_coprime.check_witness(nothing, 5, 2, 3, 2, -1)
    expect nil_input.ok to be no
    expect contains(nil_input.error, "numbers") to be yes

    set fractional to crt_coprime.check_witness(3.5, 5, 2, 3, 2, -1)
    expect fractional.ok to be no
    expect contains(fractional.error, "integers") to be yes

    set negative to crt_coprime.check_witness(-3, 5, 2, 3, 2, -1)
    expect negative.ok to be no
    expect contains(negative.error, "nonnegative") to be yes

    // Booleans, lists, records, and unicode text are all non-numeric.
    set boolean_input to crt_coprime.check_witness(yes, 5, 2, 3, 2, -1)
    expect boolean_input.ok to be no
    expect contains(boolean_input.error, "numbers") to be yes
    expect boolean_input.x is nothing to be yes

    set list_input to crt_coprime.check_witness([3], 5, 2, 3, 2, -1)
    expect list_input.ok to be no
    expect contains(list_input.error, "numbers") to be yes

    set record_input to crt_coprime.check_witness({ value: 3 }, 5, 2, 3, 2, -1)
    expect record_input.ok to be no
    expect contains(record_input.error, "numbers") to be yes

    set unicode_input to crt_coprime.check_witness("３", 5, 2, 3, 2, -1)
    expect unicode_input.ok to be no
    expect contains(unicode_input.error, "numbers") to be yes

    // Out-of-range Bezout coefficients are rejected instead of rounded.
    set large_u to crt_coprime.check_witness(3, 5, 2, 3, 9007199254740992, -1)
    expect large_u.ok to be no
    expect contains(large_u.error, "exact integer range") to be yes
    expect large_u.x is nothing to be yes

    set large_v to crt_coprime.check_witness(3, 5, 2, 3, 2, -9007199254740992)
    expect large_v.ok to be no
    expect contains(large_v.error, "exact integer range") to be yes

    // A non-coprime degenerate pair is also rejected rather than divided by 0.
    set bad_degenerate to crt_coprime.check_witness(0, 2, 5, 7, 0, 1)
    expect bad_degenerate.ok to be no
    expect contains(bad_degenerate.error, "coprime") to be yes
end

test "chinese remainder coprime translates to plain english"
    import Rean as rean
    import ChineseRemainderCoprime as crt_coprime

    set thm to crt_coprime.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect contains(translation, "chinese_remainder_coprime") to be yes
    expect contains(translation, "for every natural number m") to be yes
    expect contains(translation, "for every natural number n") to be yes
    expect contains(translation, "m and n are coprime") to be yes
    expect contains(translation, "there exists some natural number x") to be yes
    expect contains(translation, "x is congruent to a modulo m") to be yes
    expect contains(translation, "x is congruent to b modulo n") to be yes

    set uniqueness_translation to rean.translate_theorem(crt_coprime.get_uniqueness_theorem())
    expect contains(uniqueness_translation, "chinese_remainder_coprime_unique") to be yes
    expect contains(uniqueness_translation, "x % (m * n) is equal to y % (m * n)") to be yes
end

test "chinese remainder coprime passes the soundness audit"
    import Rean as rean
    import ChineseRemainderCoprime as crt_coprime

    set report to rean.audit(crt_coprime.get_theorem())
    expect report.sound to be yes
    expect contains(report.reason, "chinese_remainder_coprime") to be yes
    expect report.kernel_verified to be no
    expect contains(report.reason, "structural") to be yes

    set uniqueness_report to rean.audit(crt_coprime.get_uniqueness_theorem())
    expect uniqueness_report.sound to be yes
    expect contains(uniqueness_report.reason, "chinese_remainder_coprime_unique") to be yes
end

test "chinese remainder coprime statement accessors mirror the theorems"
    import Rean as rean
    import ChineseRemainderCoprime as crt_coprime

    set thm to crt_coprime.get_theorem()
    set statement to crt_coprime.get_statement()
    expect rean.serialize_ast(statement) to be rean.serialize_ast(thm.statement)

    set unique to crt_coprime.get_uniqueness_theorem()
    set unique_statement to crt_coprime.get_uniqueness_statement()
    expect rean.serialize_ast(unique_statement) to be rean.serialize_ast(unique.statement)

    set residues to crt_coprime.get_residues()
    expect is_list(residues) to be yes
    expect length(residues) to be 2
    expect residues[0].name to be "a"
    expect residues[1].name to be "b"
    expect crt_coprime.get_product_modulus().name to be "m * n"
end

test "chinese remainder coprime statements survive JSON AST roundtrips"
    import Rean as rean
    import ChineseRemainderCoprime as crt_coprime

    set statement to crt_coprime.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    expect rean.serialize_ast(restored) to be before_text
    expect restored.kind to be "forall"
    expect restored.param to be "m"
    expect restored.body.body.body.body.conclusion.body.right.args[2] to be "n"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text

    set uniqueness_statement to crt_coprime.get_uniqueness_theorem().statement
    set uniqueness_before to rean.serialize_ast(uniqueness_statement)
    set uniqueness_report to rean.verify_roundtrip_ast(uniqueness_statement)
    expect uniqueness_report.ok to be yes
    expect rean.serialize_ast(uniqueness_report.ast) to be uniqueness_before

    set module_roundtrip to crt_coprime.verify_roundtrip()
    expect module_roundtrip.ok to be yes
    expect module_roundtrip.ast.kind to be "forall"
    set unique_roundtrip to crt_coprime.verify_uniqueness_roundtrip()
    expect unique_roundtrip.ok to be yes
    expect unique_roundtrip.ast.kind to be "forall"
end

// This test checks that the Lean source contains the kernel gate.  The Lean
// compiler and `Lean.collectAxioms` run_cmd block are actually executed by
// ops-core/verify.sh before this suite; Redblue has no process-spawning builtin,
// so a substring check is the strongest assertion this test can make on its own.
test "chinese remainder coprime Lean source mirrors the externally executed axiom gate"
    set lean_src to files_read("lean/chinese_remainder_coprime.lean")
    expect contains(lean_src, "theorem chinese_remainder_coprime") to be yes
    expect contains(lean_src, "theorem chinese_remainder_coprime_unique") to be yes
    expect contains(lean_src, "def crtCoprimeWitness") to be yes
    expect contains(lean_src, "bezout") to be yes
    expect contains(lean_src, "Nat.Coprime") to be yes
    expect contains(lean_src, "#print axioms chinese_remainder_coprime") to be yes
    expect contains(lean_src, "#print axioms chinese_remainder_coprime_unique") to be yes
    expect contains(lean_src, "Lean.collectAxioms") to be yes
    expect contains(lean_src, "run_cmd do") to be yes
    expect contains(lean_src, "allowed.contains ax") to be yes
    expect contains(lean_src, "unexpected axioms") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
    expect contains(lean_src, "sorryAx") to be no
    expect files_read("modules/ChineseRemainderCoprime.rb") to be files_read("theorems/chinese_remainder_coprime.rb")
end
