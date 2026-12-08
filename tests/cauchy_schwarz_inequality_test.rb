// Tests for the finite-dimensional Cauchy-Schwarz inequality component

test "cauchy schwarz inequality mirrors the finite-sum statement"
    import CauchySchwarzInequality as csi

    set thm to csi.get_theorem()
    expect thm.name to be "cauchy_schwarz_inequality"
    expect thm.params[0] to be "s : List Nat"
    expect thm.params[1] to be "u : Function Nat Int"
    expect thm.params[2] to be "v : Function Nat Int"

    set s_forall to thm.statement
    expect s_forall.kind to be "forall"
    expect s_forall.param to be "s"
    expect s_forall.type to be "List Nat"

    set u_forall to s_forall.body
    expect u_forall.kind to be "forall"
    expect u_forall.param to be "u"
    expect u_forall.type to be "Function Nat Int"

    set v_forall to u_forall.body
    expect v_forall.kind to be "forall"
    expect v_forall.param to be "v"

    set inequality to v_forall.body
    expect inequality.kind to be "less_than_or_equal"
    expect inequality.left.kind to be "pow"
    expect inequality.left.exponent.name to be "2"
    expect inequality.left.base.kind to be "finset_sum"
    expect inequality.left.base.binder to be "i"
    expect inequality.left.base.domain.kind to be "var"
    expect inequality.left.base.domain.name to be "s"
    expect inequality.left.base.body.name to be "u i * v i"
    expect contains(inequality.right.name, "sum over i in s of u i ^ 2") to be yes
    expect contains(inequality.right.name, "sum over i in s of v i ^ 2") to be yes
end

test "cauchy schwarz inequality translates to plain english"
    import Rean as rean
    import CauchySchwarzInequality as csi

    set thm to csi.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect contains(translation, "cauchy_schwarz_inequality") to be yes
    expect contains(translation, "for every list of natural numbers s") to be yes
    expect contains(translation, "for every integer-valued sequence u") to be yes
    expect contains(translation, "for every integer-valued sequence v") to be yes
    expect contains(translation, "the square of (the sum over i in s of u i * v i)") to be yes
    expect contains(translation, "is less than or equal to") to be yes
    expect contains(translation, "sum over i in s of u i ^ 2") to be yes
    expect contains(translation, "sum over i in s of v i ^ 2") to be yes
end

test "cauchy schwarz translator builds finite sums from concrete index lists"
    import CauchySchwarzInequality as csi

    set sums to csi.build_finite_sums([0, 1, 2])
    expect sums.ok to be yes
    expect sums.length to be 3
    expect length(sums.indices) to be 3
    expect length(sums.hypotheses) to be 3

    expect sums.left.kind to be "pow"
    expect sums.left.base.kind to be "finset_sum"
    expect sums.left.base.binder to be "i"
    expect sums.left.base.domain.kind to be "const"
    expect sums.left.base.domain.name to be "{0, 1, 2}"
    expect sums.left.base.body.name to be "u i * v i"

    expect sums.sum_u_sq.kind to be "finset_sum"
    expect sums.sum_u_sq.domain.name to be "{0, 1, 2}"
    expect sums.sum_u_sq.body.kind to be "pow"
    expect sums.sum_u_sq.body.base.name to be "u i"
    expect sums.sum_u_sq.body.exponent.name to be "2"

    expect sums.sum_v_sq.kind to be "finset_sum"
    expect sums.sum_v_sq.body.base.name to be "v i"
    expect sums.statement.kind to be "less_than_or_equal"
end

test "cauchy schwarz translator records real index bounds"
    import CauchySchwarzInequality as csi

    set sums to csi.build_finite_sums([2, 5, 9])
    expect sums.ok to be yes
    expect sums.length to be 3
    expect sums.bounds.lower to be 2
    expect sums.bounds.upper to be 9
    expect sums.bounds.statement.kind to be "forall"
    expect sums.bounds.statement.param to be "i"
    expect sums.bounds.statement.body.kind to be "element_of"
    expect sums.bounds.statement.body.set_expr.name to be "{2, 5, 9}"

    expect length(sums.index_bounds) to be 3
    expect sums.index_bounds[0].index to be 2
    expect sums.index_bounds[0].lower to be 0
    expect sums.index_bounds[0].upper to be 9
    expect sums.index_bounds[0].valid to be yes
    expect sums.index_bounds[1].index to be 5
    expect sums.index_bounds[2].index to be 9
    expect sums.index_bounds[2].valid to be yes

    set direct_bounds to csi.get_index_bounds([2, 5, 9])
    expect direct_bounds.ok to be yes
    expect direct_bounds.lower to be 2
    expect direct_bounds.upper to be 9
    expect direct_bounds.statement.body.set_expr.name to be "{2, 5, 9}"

    set aliased to csi.build_finite_sum_hypotheses([2, 5, 9])
    expect aliased.ok to be yes
    expect aliased.bounds.lower to be 2
    expect aliased.bounds.upper to be 9
    expect aliased.statement.kind to be "less_than_or_equal"
end

test "cauchy schwarz translator rejects out-of-domain indices"
    import CauchySchwarzInequality as csi

    set negative to csi.get_index_bounds([-5])
    expect negative.ok to be no
    expect contains(negative.error, "nonnegative integer") to be yes

    set negative_sums to csi.build_finite_sums([3, -1])
    expect negative_sums.ok to be no
    expect contains(negative_sums.error, "nonnegative integer") to be yes

    set fractional to csi.get_index_bounds([1, 2.5])
    expect fractional.ok to be no
    expect contains(fractional.error, "nonnegative integer") to be yes

    set huge_index to csi.get_index_bounds([1000001])
    expect huge_index.ok to be no
    expect contains(huge_index.error, "nonnegative integer") to be yes

end

test "cauchy schwarz translator names duplicate indices as a multiset"
    import CauchySchwarzInequality as csi

    set duplicate to csi.get_index_bounds([5, 5, 5])
    expect duplicate.ok to be yes
    expect duplicate.lower to be 5
    expect duplicate.upper to be 5
    expect duplicate.statement.body.set_expr.name to be "[5, 5, 5]"

    set duplicate_sums to csi.build_finite_sums([5, 5, 5])
    expect duplicate_sums.ok to be yes
    expect duplicate_sums.left.base.domain.name to be "[5, 5, 5]"
    expect contains(duplicate_sums.left.base.domain.name, "{") to be no
    expect csi._index_domain_name([5, 5, 5]) to be "[5, 5, 5]"
end

test "cauchy schwarz translator rejects text injection in index domains"
    import Rean as rean
    import CauchySchwarzInequality as csi

    set payload to "0} of u i ^ 2) * (sum over i in {1"
    set injected to csi.build_finite_sums([payload])
    expect injected.ok to be no
    expect contains(injected.error, "nonnegative integer") to be yes
    expect injected.left is nothing to be yes
    expect injected.statement is nothing to be yes

    set injected_bounds to csi.get_index_bounds([payload])
    expect injected_bounds.ok to be no
    expect injected_bounds.statement is nothing to be yes
    expect csi._index_domain_name([payload]) to be "{}"
    expect csi._join_values([payload]) to be ""

    set separated to csi.build_finite_sums(["1\u20282"])
    expect separated.ok to be no

    set injected_domain to { kind: "const", name: "{0} of u i ^ 2) * (sum over i in {1" }
    set injected_sum to { kind: "finset_sum", binder: "i", domain: injected_domain, body: { kind: "var", name: "u i" } }
    expect rean.validate_ast(injected_sum).valid to be no
    expect contains(rean.validate_ast(injected_sum).error, "finite numeric set") to be yes

    set injected_statement to { kind: "less_than_or_equal", left: injected_sum, right: { kind: "const", name: "0" } }
    set injected_theorem to { kind: "theorem", name: "injected_theorem", params: [], statement: injected_statement, proof_steps: [ { kind: "tactic_step", tactic: "rfl", explanation: "reflexivity" } ] }
    expect rean.audit(injected_theorem).sound to be no

    set numeric_domain to { kind: "const", name: "{0, 1, 2}" }
    set numeric_sum to { kind: "finset_sum", binder: "i", domain: numeric_domain, body: { kind: "var", name: "u i" } }
    expect rean.validate_ast(numeric_sum).valid to be yes

    set multiset_domain to { kind: "const", name: "[5, 5, 5]" }
    set multiset_sum to { kind: "finset_sum", binder: "i", domain: multiset_domain, body: { kind: "var", name: "u i" } }
    expect rean.validate_ast(multiset_sum).valid to be yes

    set range_domain to { kind: "const", name: "range n" }
    set range_sum to { kind: "finset_sum", binder: "k", domain: range_domain, body: { kind: "var", name: "k" } }
    expect rean.validate_ast(range_sum).valid to be yes

    set var_domain to { kind: "var", name: "s" }
    set var_sum to { kind: "finset_sum", binder: "i", domain: var_domain, body: { kind: "var", name: "u i" } }
    expect rean.validate_ast(var_sum).valid to be yes

    set injected_var_domain to { kind: "var", name: "s) * (sum over i in {1" }
    set injected_var_sum to { kind: "finset_sum", binder: "i", domain: injected_var_domain, body: { kind: "var", name: "u i" } }
    expect rean.validate_ast(injected_var_sum).valid to be no
    set newline_var_domain to { kind: "var", name: "s\nINJECTED" }
    set newline_var_sum to { kind: "finset_sum", binder: "i", domain: newline_var_domain, body: { kind: "var", name: "u i" } }
    expect rean.validate_ast(newline_var_sum).valid to be no
end

test "cauchy schwarz translator bounds errors keep the full result shape"
    import CauchySchwarzInequality as csi

    set missing to csi.build_finite_sums(nothing)
    expect missing.ok to be no
    expect length(missing.indices) to be 0
    expect is_list(missing.index_bounds) to be yes
    expect length(missing.index_bounds) to be 0
    expect is_record(missing.bounds) to be yes
    expect missing.bounds.lower to be 0
    expect missing.bounds.upper to be 0
    expect missing.bounds.statement is nothing to be yes
    expect is_list(missing.hypotheses) to be yes
    expect length(missing.hypotheses) to be 0
    expect missing.sum_u_sq is nothing to be yes
    expect missing.sum_v_sq is nothing to be yes
    expect missing.dot is nothing to be yes
    expect missing.left is nothing to be yes
    expect missing.right is nothing to be yes
    expect missing.statement is nothing to be yes

    set bad_bounds to csi.get_index_bounds(nothing)
    expect bad_bounds.ok to be no
    expect length(bad_bounds.indices) to be 0
    expect is_list(bad_bounds.bounds) to be yes
    expect length(bad_bounds.bounds) to be 0
    expect bad_bounds.statement is nothing to be yes
end

test "cauchy schwarz translator bounds the number of indices"
    import CauchySchwarzInequality as csi

    set too_many to []
    set i to 0
    while i < 257
        set too_many to push(too_many, i)
        set i to i + 1
    end
    set result to csi.build_finite_sums(too_many)
    expect result.ok to be no
    expect contains(result.error, "at most 256 entries") to be yes
    expect result.left is nothing to be yes
end

test "cauchy schwarz translator handles empty and malformed index lists"
    import CauchySchwarzInequality as csi

    set empty_sums to csi.build_finite_sums([])
    expect empty_sums.ok to be yes
    expect empty_sums.length to be 0
    expect length(empty_sums.index_bounds) to be 0
    expect empty_sums.left.base.domain.name to be "{}"

    set empty_bounds to csi.get_index_bounds([])
    expect empty_bounds.ok to be yes
    expect empty_bounds.upper to be 0
    expect empty_bounds.statement.body.set_expr.name to be "{}"

    set missing to csi.build_finite_sums(nothing)
    expect missing.ok to be no
    expect contains(missing.error, "concrete list") to be yes

    set bad_bounds to csi.get_index_bounds(nothing)
    expect bad_bounds.ok to be no
    expect contains(bad_bounds.error, "concrete list") to be yes

    set scalar to csi.build_finite_sums(42)
    expect scalar.ok to be no
    expect contains(scalar.error, "concrete list") to be yes
end

test "cauchy schwarz inequality passes the soundness audit"
    import Rean as rean
    import CauchySchwarzInequality as csi

    set report to rean.audit(csi.get_theorem())

    expect report.sound to be yes
    expect contains(report.reason, "cauchy_schwarz_inequality") to be yes
    expect report.kernel_verified to be no
    expect contains(report.reason, "structural") to be yes
end

test "cauchy schwarz inequality proof walkthrough follows the discriminant proof"
    import Rean as rean
    import CauchySchwarzInequality as csi

    set walk to rean.explain_proof(csi.get_theorem())

    expect contains(walk, "intro s u v") to be yes
    expect contains(walk, "weightedSq_nonneg") to be yes
    expect contains(walk, "weightedSq_identity") to be yes
    expect contains(walk, "by_cases hB : B = 0") to be yes
    expect contains(walk, "omega") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "cauchy schwarz inequality statement survives a JSON AST roundtrip"
    import Rean as rean
    import CauchySchwarzInequality as csi

    set statement to csi.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.body.body.kind to be "less_than_or_equal"
    expect restored.body.body.body.left.kind to be "pow"
    expect restored.body.body.body.left.base.kind to be "finset_sum"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "cauchy schwarz inequality module exposes its own roundtrip verification"
    import CauchySchwarzInequality as csi

    set report to csi.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "s"
    expect contains(report.text, "\"cauchy_schwarz_inequality\"") to be no
    expect contains(report.text, "\"forall\"") to be yes
end

test "cauchy schwarz inequality Lean source is placeholder free and pinned"
    import CauchySchwarzInequality as csi

    set lean_src to files_read("lean/cauchy_schwarz_inequality.lean")
    expect contains(lean_src, "theorem cauchy_schwarz_inequality") to be yes
    expect contains(lean_src, "def sumSq") to be yes
    expect contains(lean_src, "def dot") to be yes
    expect contains(lean_src, "def weightedSq") to be yes
    expect contains(lean_src, "theorem weightedSq_expand") to be yes
    expect contains(lean_src, "theorem weightedSq_identity") to be yes
    expect contains(lean_src, "theorem dot_eq_zero_of_sumSq_eq_zero") to be yes
    expect contains(lean_src, "#print axioms cauchy_schwarz_inequality") to be yes
    expect contains(lean_src, "Lean.collectAxioms") to be yes
    expect contains(lean_src, "unexpected axioms") to be yes
    expect contains(lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
    expect contains(lean_src, "sumSq [0, 1, 2] (fun i => (i : Int) + 1) = 14") to be yes
    expect contains(lean_src, "dot [0, 1, 2]") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no

    set toolchain to files_read("lean-toolchain")
    expect contains(toolchain, "leanprover/lean4:v4.36.0") to be yes
    set manifest to files_read("rb.toml")
    expect contains(manifest, "target_version = \"4.36.0\"") to be yes
end
