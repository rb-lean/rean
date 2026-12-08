// Tests for Euler's Theorem for Modular Exponentiation component

test "euler theorem mirrors the coprime modular exponentiation statement"
    import EulerTheorem as euler

    set thm to euler.get_theorem()
    expect thm.name to be "euler_theorem"
    expect thm.params[0] to be "a : Nat"
    expect thm.params[1] to be "n : Nat"
    expect thm.params[2] to be "hcop : Nat.Coprime a n"
    expect thm.params[3] to be "hn : 0 < n"

    set forall_a to thm.statement
    expect forall_a.kind to be "forall"
    expect forall_a.param to be "a"
    expect forall_a.type to be "Nat"

    set forall_n to forall_a.body
    expect forall_n.kind to be "forall"
    expect forall_n.param to be "n"
    expect forall_n.type to be "Nat"

    set coprime_implication to forall_n.body
    expect coprime_implication.kind to be "implies"
    expect coprime_implication.premise.kind to be "predicate"
    expect coprime_implication.premise.name to be "Coprime"
    expect coprime_implication.premise.args[0] to be "a"
    expect coprime_implication.premise.args[1] to be "n"

    set positive_implication to coprime_implication.conclusion
    expect positive_implication.kind to be "implies"
    expect positive_implication.premise.kind to be "greater_than"
    expect positive_implication.premise.left.name to be "n"
    expect positive_implication.premise.right.kind to be "const"
    expect positive_implication.premise.right.name to be "0"

    set conclusion to positive_implication.conclusion
    expect conclusion.kind to be "predicate"
    expect conclusion.name to be "ModEq"
    expect conclusion.args[2].kind to be "var"
    expect conclusion.args[2].name to be "n"

    set modular_power to conclusion.args[0]
    expect modular_power.kind to be "pow"
    expect modular_power.base.kind to be "var"
    expect modular_power.base.name to be "a"
    expect modular_power.exponent.kind to be "app"
    expect modular_power.exponent.fn.kind to be "const"
    expect modular_power.exponent.fn.name to be "Nat.totient"
    expect modular_power.exponent.arg.kind to be "var"
    expect modular_power.exponent.arg.name to be "n"

    expect conclusion.args[1].kind to be "const"
    expect conclusion.args[1].name to be "1"
end

test "euler theorem translates to exact plain english"
    import Rean as rean
    import EulerTheorem as euler

    set translation to rean.translate_theorem(euler.get_theorem())

    expect translation to be "Theorem 'euler_theorem': for every natural number a, for every natural number n, if a and n are coprime, then if n is greater than 0, then a raised to the power the Euler totient of n is congruent to 1 modulo n holds"
    expect contains(translation, "<invalid") to be no
    expect contains(translation, "gcd") to be no
    expect contains(translation, " and  are coprime") to be no
end

test "euler theorem passes the structural soundness audit"
    import Rean as rean
    import EulerTheorem as euler

    set report to rean.audit(euler.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "euler_theorem") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no
end

test "euler theorem proof walkthrough follows the residue permutation"
    import Rean as rean
    import EulerTheorem as euler

    set walk to rean.explain_proof(euler.get_theorem())

    expect contains(walk, "reducedResidues") to be yes
    expect contains(walk, "mulIndex_mem") to be yes
    expect contains(walk, "mulIndex_inj") to be yes
    expect contains(walk, "perm_of_nodup_subset_length") to be yes
    expect contains(walk, "hpermResidues") to be yes
    expect contains(walk, "List.Perm.prod_nat") to be yes
    expect contains(walk, "residueProduct_coprime") to be yes
    expect contains(walk, "mod_eq_of_mul_mod_eq_left") to be yes
    expect contains(walk, "Nat.totient") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "euler theorem statement survives a JSON AST roundtrip"
    import Rean as rean
    import EulerTheorem as euler

    set statement to euler.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.kind to be "forall"
    expect restored.body.body.premise.kind to be "predicate"
    expect restored.body.body.premise.name to be "Coprime"
    expect restored.body.body.conclusion.premise.kind to be "greater_than"
    expect restored.body.body.conclusion.conclusion.kind to be "predicate"
    expect restored.body.body.conclusion.conclusion.name to be "ModEq"
    expect restored.body.body.conclusion.conclusion.args[0].kind to be "pow"
    expect restored.body.body.conclusion.conclusion.args[0].exponent.fn.name to be "Nat.totient"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "euler theorem module delegates to the validated roundtrip path"
    import Rean as rean
    import EulerTheorem as euler

    set expected_text to rean.serialize_ast(euler.get_statement())
    set report to euler.verify_roundtrip()

    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "a"
    expect rean.serialize_ast(report.ast) to be expected_text
    expect report.text to be expected_text
    expect contains(report.text, "\"euler_theorem\"") to be no
    expect contains(report.text, "\"ModEq\"") to be yes
    expect contains(report.text, "\"Nat.totient\"") to be yes
end

test "euler theorem residue list helper returns the reduced residue application"
    import Rean as rean
    import EulerTheorem as euler

    set residues to euler.get_residue_list()
    expect residues.kind to be "app"
    expect residues.fn.kind to be "const"
    expect residues.fn.name to be "reducedResidues"
    expect residues.arg.kind to be "var"
    expect residues.arg.name to be "n"
    expect rean.validate_ast(residues).valid to be yes
    set expected to rean.make_app(rean.make_const("reducedResidues"), rean.make_var("n"))
    expect rean.serialize_ast(residues) to be rean.serialize_ast(expected)
end

test "euler theorem predicate arity is enforced exactly"
    import Rean as rean

    set coprime_one to rean.validate_ast({ kind: "predicate", name: "Coprime", args: [{ kind: "var", name: "a" }] })
    expect coprime_one.valid to be no
    expect contains(coprime_one.error, "exactly 2") to be yes
    set coprime_three to rean.validate_ast({ kind: "predicate", name: "Coprime", args: [{ kind: "var", name: "a" }, { kind: "var", name: "n" }, { kind: "var", name: "x" }] })
    expect coprime_three.valid to be no
    set coprime_two to rean.validate_ast({ kind: "predicate", name: "Coprime", args: [{ kind: "var", name: "a" }, { kind: "var", name: "n" }] })
    expect coprime_two.valid to be yes

    set modeq_two to rean.validate_ast({ kind: "predicate", name: "ModEq", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }] })
    expect modeq_two.valid to be no
    expect contains(modeq_two.error, "exactly 3") to be yes
    set modeq_four to rean.validate_ast({ kind: "predicate", name: "ModEq", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }, { kind: "var", name: "n" }, { kind: "var", name: "x" }] })
    expect modeq_four.valid to be no
    set modeq_three to rean.validate_ast({ kind: "predicate", name: "ModEq", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }, { kind: "var", name: "n" }] })
    expect modeq_three.valid to be yes

    set prime_zero to rean.validate_ast({ kind: "predicate", name: "Prime", args: [] })
    expect prime_zero.valid to be no
    set prime_two to rean.validate_ast({ kind: "predicate", name: "Prime", args: [{ kind: "var", name: "p" }, { kind: "var", name: "q" }] })
    expect prime_two.valid to be no
    set prime_one to rean.validate_ast({ kind: "predicate", name: "Prime", args: [{ kind: "var", name: "p" }] })
    expect prime_one.valid to be yes
    set prime_target to rean.validate_ast({ kind: "predicate", name: "Prime", target: "p" })
    expect prime_target.valid to be yes

    set irrational_target to rean.validate_ast({ kind: "predicate", name: "Irrational", target: "Real.sqrt 2" })
    expect irrational_target.valid to be yes
    set irrational_two to rean.validate_ast({ kind: "predicate", name: "Irrational", args: [{ kind: "var", name: "x" }, { kind: "var", name: "y" }] })
    expect irrational_two.valid to be no
    set even_two to rean.validate_ast({ kind: "predicate", name: "Even", args: [{ kind: "var", name: "x" }, { kind: "var", name: "y" }] })
    expect even_two.valid to be no
    set odd_zero to rean.validate_ast({ kind: "predicate", name: "Odd", args: [] })
    expect odd_zero.valid to be no

    set triangle_two to rean.validate_ast({ kind: "predicate", name: "IsRightTriangle", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }] })
    expect triangle_two.valid to be no
    set triangle_three to rean.validate_ast({ kind: "predicate", name: "IsRightTriangle", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }, { kind: "var", name: "c" }] })
    expect triangle_three.valid to be yes
    set triangle_abc to rean.validate_ast({ kind: "predicate", name: "IsRightTriangle", a: "a", b: "b", c: "c" })
    expect triangle_abc.valid to be yes

    set coprime_text to rean.translate({ kind: "predicate", name: "Coprime", args: [{ kind: "var", name: "a" }] })
    expect contains(coprime_text, "<invalid Coprime") to be yes
    expect contains(coprime_text, "exactly 2") to be yes
    expect contains(coprime_text, "are coprime") to be no
    set modeq_text to rean.translate({ kind: "predicate", name: "ModEq", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }] })
    expect contains(modeq_text, "<invalid ModEq") to be yes
    expect contains(modeq_text, "exactly 3") to be yes
    expect contains(modeq_text, "is congruent to") to be no
    set prime_text to rean.translate({ kind: "predicate", name: "Prime", args: [] })
    expect contains(prime_text, "<invalid Prime") to be yes
    expect contains(prime_text, "is a prime number") to be no
    set triangle_text to rean.translate({ kind: "predicate", name: "IsRightTriangle", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }] })
    expect contains(triangle_text, "<invalid IsRightTriangle") to be yes
    expect contains(triangle_text, "forms a right triangle") to be no

    set malformed_statement to { kind: "forall", param: "a", type: "Nat", body: { kind: "predicate", name: "Coprime", args: [{ kind: "var", name: "a" }] } }
    set malformed_thm to { kind: "theorem", name: "malformed_coprime", params: [], statement: malformed_statement, proof_steps: [{ kind: "tactic_step", tactic: "intro a", explanation: "Fix a." }] }
    expect rean.audit(malformed_thm).sound to be no
end

test "euler theorem audit rejects nil and trust escapes"
    import Rean as rean
    import EulerTheorem as euler

    set nil_report to rean.audit(nothing)
    expect nil_report.sound to be no
    expect contains(nil_report.reason, "empty") to be yes

    set sorry_thm to { kind: "theorem", name: "bad_theorem", params: [], statement: euler.get_statement(), proof_steps: [ { kind: "tactic_step", tactic: "sorry", explanation: "pretend" } ] }
    set sorry_report to rean.audit(sorry_thm)
    expect sorry_report.sound to be no
    expect contains(sorry_report.reason, "sorry") to be yes

    set native_thm to { kind: "theorem", name: "bad_theorem", params: [], statement: euler.get_statement(), proof_steps: [ { kind: "tactic_step", tactic: "native_decide", explanation: "pretend" } ] }
    set native_report to rean.audit(native_thm)
    expect native_report.sound to be no
    expect contains(native_report.reason, "forbidden") to be yes
end

test "euler theorem Lean source is sorry-free and proves the modular statement"
    set lean_src to files_read("lean/euler_theorem.lean")

    expect contains(lean_src, "theorem euler_theorem") to be yes
    expect contains(lean_src, "Nat.Coprime a n") to be yes
    expect contains(lean_src, "Nat.ModEq n (a ^ Nat.totient n) 1") to be yes
    expect contains(lean_src, "reducedResidues") to be yes
    expect contains(lean_src, "mulIndex") to be yes
    expect contains(lean_src, "residueProduct_coprime") to be yes
    expect contains(lean_src, "#print axioms euler_theorem") to be yes
    expect contains(lean_src, "Lean.collectAxioms") to be yes
    expect contains(lean_src, "unexpected axioms") to be yes
    expect contains(lean_src, "``EulerTheorem.euler_theorem") to be yes
    expect contains(lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
    expect contains(lean_src, "sorryAx") to be no
    expect contains(lean_src, "native_decide") to be no
    expect contains(lean_src, "implemented_by") to be no
    expect contains(lean_src, "ofReduceBool") to be no
    expect contains(lean_src, "axiom ") to be no
    expect contains(lean_src, "constant ") to be no
    expect contains(lean_src, "opaque ") to be no
    expect contains(lean_src, "unsafe ") to be no
    expect contains(lean_src, "extern ") to be no
end
