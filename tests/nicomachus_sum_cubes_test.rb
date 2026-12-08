// Tests for Nicomachus's Theorem (Sum of Cubes) component

test "nicomachus theorem mirrors the Lean range identity"
    import NicomachusSumCubes as nicomachus

    set thm to nicomachus.get_theorem()
    expect thm.name to be "nicomachus_sum_cubes"
    expect thm.params[0] to be "n : Nat"

    set n_forall to thm.statement
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set identity to n_forall.body
    expect identity.kind to be "equals"

    set cube_sum to identity.left
    expect cube_sum.kind to be "sum_range"
    expect cube_sum.binder to be "i"
    expect cube_sum.domain.kind to be "const"
    expect cube_sum.domain.name to be "range n"
    expect cube_sum.body.kind to be "pow"
    expect cube_sum.body.base.kind to be "var"
    expect cube_sum.body.base.name to be "i"
    expect cube_sum.body.exponent.kind to be "const"
    expect cube_sum.body.exponent.name to be "3"

    set square to identity.right
    expect square.kind to be "pow"
    expect square.base.kind to be "sum_range"
    expect square.base.binder to be "i"
    expect square.base.domain.kind to be "const"
    expect square.base.domain.name to be "range n"
    expect square.base.body.kind to be "var"
    expect square.base.body.name to be "i"
    expect square.exponent.kind to be "const"
    expect square.exponent.name to be "2"
end

test "nicomachus theorem exposes the triangular closed form"
    import NicomachusSumCubes as nicomachus

    set tri_sum to nicomachus.get_tri_sum()
    expect tri_sum.kind to be "sum_range"
    expect tri_sum.binder to be "i"
    expect tri_sum.domain.name to be "range n"
    expect tri_sum.body.name to be "i"

    set closed_form to nicomachus.get_closed_form()
    expect closed_form.kind to be "equals"
    expect closed_form.left.kind to be "mul"
    expect closed_form.left.left.name to be "2"
    expect closed_form.left.right.kind to be "sum_range"
    expect closed_form.right.kind to be "mul"
    expect closed_form.right.left.name to be "n"
    expect closed_form.right.right.kind to be "sub"
    expect closed_form.right.right.left.kind to be "var"
    expect closed_form.right.right.left.name to be "n"
    expect closed_form.right.right.right.kind to be "const"
    expect closed_form.right.right.right.name to be "1"

    set lemmas to nicomachus.get_lemmas()
    expect is_list(lemmas) to be yes
    expect length(lemmas) to be 5
    expect contains(lemmas[0].tactic, "triSum_succ") to be yes
    expect contains(lemmas[1].tactic, "cubeSum_succ") to be yes
    expect contains(lemmas[2].tactic, "double_triSum_succ") to be yes
    expect contains(lemmas[3].tactic, "double_triSum") to be yes
    expect contains(lemmas[4].tactic, "nicomachus_step") to be yes
end

test "nicomachus theorem translates to plain english"
    import Rean as rean
    import NicomachusSumCubes as nicomachus

    set thm to nicomachus.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'nicomachus_sum_cubes': for every natural number n, the sum over i in range n of i cubed is equal to the square of (the sum over i in range n of i) holds"
    expect contains(translation, "the sum over i in range n of i squared") to be no
    expect contains(translation, "the square of (the sum over i in range n of i)") to be yes
end

test "nicomachus translation disambiguates powers of compound expressions"
    import Rean as rean

    set atomic_square to rean.translate({ kind: "pow", base: { kind: "var", name: "n" }, exponent: { kind: "const", name: "2" } })
    expect atomic_square to be "n squared"

    set atomic_cube to rean.translate({ kind: "pow", base: { kind: "var", name: "i" }, exponent: { kind: "const", name: "3" } })
    expect atomic_cube to be "i cubed"

    set sum_base to { kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "i" } }
    set sum_square to rean.translate({ kind: "pow", base: sum_base, exponent: { kind: "const", name: "2" } })
    expect sum_square to be "the square of (the sum over i in range n of i)"

    set sum_cube to rean.translate({ kind: "pow", base: sum_base, exponent: { kind: "const", name: "3" } })
    expect sum_cube to be "the cube of (the sum over i in range n of i)"

    set product_base to { kind: "mul", left: { kind: "var", name: "a" }, right: { kind: "var", name: "b" } }
    set product_square to rean.translate({ kind: "pow", base: product_base, exponent: { kind: "const", name: "2" } })
    expect product_square to be "the square of (a multiplied by b)"

    set variable_exponent to rean.translate({ kind: "pow", base: sum_base, exponent: { kind: "var", name: "k" } })
    expect variable_exponent to be "the value (the sum over i in range n of i) raised to the power k"
end

test "nicomachus theorem passes the structural soundness audit"
    import Rean as rean
    import NicomachusSumCubes as nicomachus

    set report to rean.audit(nicomachus.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "nicomachus_sum_cubes") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no
end

test "nicomachus proof walkthrough follows the Lean induction"
    import Rean as rean
    import NicomachusSumCubes as nicomachus

    set walk to rean.explain_proof(nicomachus.get_theorem())

    expect contains(walk, "induction n with") to be yes
    expect contains(walk, "cubeSum_succ") to be yes
    expect contains(walk, "triSum_succ") to be yes
    expect contains(walk, "double_triSum") to be yes
    expect contains(walk, "nicomachus_step") to be yes
    expect contains(walk, "grind") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "nicomachus statement survives a JSON AST roundtrip"
    import Rean as rean
    import NicomachusSumCubes as nicomachus

    set statement to nicomachus.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.kind to be "equals"
    expect restored.body.left.kind to be "sum_range"
    expect restored.body.left.body.kind to be "pow"
    expect restored.body.left.body.base.name to be "i"
    expect restored.body.left.body.exponent.name to be "3"
    expect restored.body.right.kind to be "pow"
    expect restored.body.right.base.kind to be "sum_range"
    expect restored.body.right.base.body.name to be "i"
    expect restored.body.right.exponent.name to be "2"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "nicomachus module exposes its own roundtrip verification"
    import NicomachusSumCubes as nicomachus

    set report to nicomachus.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "n"
    expect contains(report.text, "\"sum_range\"") to be yes
    expect contains(report.text, "\"pow\"") to be yes
end

test "nicomachus validator rejects malformed sum and power nodes"
    import Rean as rean

    set missing_binder to rean.validate_ast({ kind: "sum_range", binder: "", domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "i" } })
    expect missing_binder.valid to be no
    expect contains(missing_binder.error, "sum_range") to be yes

    set missing_body to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" } })
    expect missing_body.valid to be no
    expect contains(missing_body.error, "sum_range") to be yes

    set missing_exponent to rean.validate_ast({ kind: "pow", base: { kind: "var", name: "i" } })
    expect missing_exponent.valid to be no
    expect contains(missing_exponent.error, "pow") to be yes

    set unsafe_domain to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "i" } })
    expect unsafe_domain.valid to be no
    expect contains(unsafe_domain.error, "domain") to be yes
end

test "nicomachus Lean source is proof-complete and covers edge cases"
    set lean_src to files_read("lean/nicomachus_sum_cubes.lean")

    expect contains(lean_src, "def triSum") to be yes
    expect contains(lean_src, "def cubeSum") to be yes
    expect contains(lean_src, "theorem triSum_succ") to be yes
    expect contains(lean_src, "theorem cubeSum_succ") to be yes
    expect contains(lean_src, "theorem double_triSum_succ") to be yes
    expect contains(lean_src, "theorem double_triSum") to be yes
    expect contains(lean_src, "theorem nicomachus_step") to be yes
    expect contains(lean_src, "theorem nicomachus_sum_cubes") to be yes
    expect contains(lean_src, "theorem nicomachus_sum_cubes_list") to be yes
    expect contains(lean_src, "theorem nicomachus_sum_cubes_forall") to be yes
    expect contains(lean_src, "theorem nicomachus_sum_cubes_shifted") to be yes
    expect contains(lean_src, "#print axioms nicomachus_sum_cubes") to be yes
    expect contains(lean_src, "cubeSum 0 = 0") to be yes
    expect contains(lean_src, "cubeSum 5 = 100") to be yes
    expect contains(lean_src, "cubeSum 10 = 2025") to be yes
    expect contains(lean_src, "cubeSum 5 ≠ 99") to be yes
    expect contains(lean_src, "cubeSum 10 ≠ 2024") to be yes
    expect contains(lean_src, "Lean.collectAxioms") to be yes
    expect contains(lean_src, "unexpected axioms") to be yes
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

test "nicomachus module rejects unsafe and malformed statements before translation"
    import Rean as rean
    import NicomachusSumCubes as nicomachus

    set bad_domain to { kind: "theorem", name: "bad_nicomachus", statement: { kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "i" } }, proof_steps: [] }
    set bad_domain_text to rean.translate_theorem(bad_domain)
    expect contains(bad_domain_text, "invalid statement") to be yes
    expect contains(bad_domain_text, "../../etc/passwd") to be no

    set bad_var_domain to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "../escape" }, body: { kind: "var", name: "i" } })
    expect bad_var_domain.valid to be no

    set safe_range_domain to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "i" } })
    expect safe_range_domain.valid to be yes

    set nested_bad_pow to rean.validate_ast({ kind: "pow", base: { kind: "pow", base: { kind: "var", name: "i" } }, exponent: { kind: "const", name: "2" } })
    expect nested_bad_pow.valid to be no
    expect contains(nested_bad_pow.error, "pow") to be yes

    set missing_pow_base to rean.validate_ast({ kind: "pow", exponent: { kind: "const", name: "2" } })
    expect missing_pow_base.valid to be no
    expect contains(missing_pow_base.error, "pow") to be yes

    expect nicomachus.verify_roundtrip().ok to be yes
end

test "nicomachus closed form uses an unambiguous subtraction node"
    import Rean as rean
    import NicomachusSumCubes as nicomachus

    set closed_form to nicomachus.get_closed_form()
    set translation to rean.translate(closed_form)
    expect translation to be "2 multiplied by the sum over i in range n of i is equal to n multiplied by (n minus 1)"
    expect contains(translation, "n multiplied by n minus 1") to be no

    set valid_sub to rean.validate_ast({ kind: "sub", left: { kind: "var", name: "n" }, right: { kind: "const", name: "1" } })
    expect valid_sub.valid to be yes

    set invalid_sub to rean.validate_ast({ kind: "sub", left: { kind: "var", name: "n" } })
    expect invalid_sub.valid to be no
    expect contains(invalid_sub.error, "sub") to be yes
end

test "nicomachus audit rejects unsafe trust escapes and malformed parameters"
    import Rean as rean
    import NicomachusSumCubes as nicomachus

    set base to nicomachus.get_theorem()
    set forbidden to ["sorry", "admit", "native_decide", "ofReduceBool", "implemented_by", "axiom", "constant", "opaque", "unsafe", "extern"]
    set fi to 0
    while fi < length(forbidden)
        set bad_step to { kind: "theorem", name: "unsafe_nicomachus", params: base.params, statement: base.statement, proof_steps: [ { kind: "tactic_step", tactic: forbidden[fi], explanation: "unsafe shortcut" } ] }
        set bad_report to rean.audit(bad_step)
        expect bad_report.sound to be no
        set fi to fi + 1
    end

    set mismatched to { kind: "theorem", name: "mismatched_nicomachus", params: ["m : Nat"], statement: base.statement, proof_steps: base.proof_steps }
    set mismatch_report to rean.audit(mismatched)
    expect mismatch_report.sound to be no
    expect contains(mismatch_report.reason, "binder") to be yes

    set bad_param_list to { kind: "theorem", name: "bad_param_list", params: "n : Nat", statement: base.statement, proof_steps: base.proof_steps }
    expect rean.audit(bad_param_list).sound to be no

    set bad_param_entry to { kind: "theorem", name: "bad_param_entry", params: ["bad param!"], statement: base.statement, proof_steps: base.proof_steps }
    set bad_entry_report to rean.audit(bad_param_entry)
    expect bad_entry_report.sound to be no
    expect contains(bad_entry_report.reason, "parameter") to be yes
end

test "nicomachus serialization and roundtrip enforce budgets before stringify"
    import Rean as rean

    set deep to { kind: "var", name: "x" }
    set deep_i to 0
    while deep_i < 300
        set deep to { kind: "not", operand: deep }
        set deep_i to deep_i + 1
    end

    set deep_json to rean.serialize_ast(deep)
    expect contains(deep_json, "maximum depth") to be yes
    expect length(deep_json) < 4096 to be yes

    set deep_roundtrip to rean.roundtrip_ast(deep)
    expect deep_roundtrip.ok to be no
    expect contains(deep_roundtrip.error, "maximum depth") to be yes

    set many_args to []
    set arg_i to 0
    while arg_i < 10001
        set many_args to push(many_args, "x")
        set arg_i to arg_i + 1
    end
    set bulk to { kind: "predicate", name: "Bulk", args: many_args }
    set bulk_json to rean.serialize_ast(bulk)
    expect contains(bulk_json, "maximum node count") to be yes
    expect length(bulk_json) < 4096 to be yes
    set bulk_roundtrip to rean.roundtrip_ast(bulk)
    expect bulk_roundtrip.ok to be no
    expect contains(bulk_roundtrip.error, "maximum node count") to be yes
end

test "nicomachus proof walkthrough bounds raw step text before sanitizing"
    import Rean as rean
    import NicomachusSumCubes as nicomachus

    set big_text to "x"
    set big_i to 0
    while big_i < 17
        set big_text to big_text + big_text
        set big_i to big_i + 1
    end
    expect length(big_text) > 100000 to be yes

    set base to nicomachus.get_theorem()
    set big_thm to { kind: "theorem", name: "big_nicomachus", params: base.params, statement: base.statement, proof_steps: [ { kind: "tactic_step", tactic: big_text, explanation: "oversized" } ] }
    set walk to rean.explain_proof(big_thm)
    expect contains(walk, "truncated") to be yes
    expect length(walk) < 4096 to be yes
    expect contains(walk, big_text) to be no
end

test "nicomachus sanitizer strips bidi and unicode tag format characters"
    import Rean as rean

    set alm_text to rean.translate({ kind: "var", name: "x\u061CFAKE" })
    expect contains(alm_text, "\u061C") to be no

    set mvs_text to rean.translate({ kind: "var", name: "x\u180EFAKE" })
    expect contains(mvs_text, "\u180E") to be no

    set tag_char to json.parse("\"\\uDB40\\uDC41\"")
    expect length(tag_char) to be 1
    set tag_text to rean.translate({ kind: "var", name: "x" + tag_char + "FAKE" })
    expect contains(tag_text, tag_char) to be no

    set tag_type to rean.type_to_english("Nat" + tag_char)
    expect contains(tag_type, tag_char) to be no
end

test "nicomachus module delegates roundtrip validation to Rean"
    import NicomachusSumCubes as nicomachus

    set module_src to files_read("modules/NicomachusSumCubes.rb")
    expect contains(module_src, "verify_roundtrip_ast") to be yes
    expect contains(module_src, "json.stringify(statement)") to be no
end
