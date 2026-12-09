// Master Test Suite Runner for Rean
// Executes tests and verifies mathematical soundness

import Rean as rean
import EuclidPrimes as euclid
import InfinitudeOfPrimes as infinitude_primes
import Pythagoras as pyth
import Sqrt2Irrational as sqrt2
import Pigeonhole as pigeon
import BinomialTheorem as binomial
import CauchySchwarz as cauchy
import CauchySchwarzInequality as csi
import ChineseRemainder as crt
import ChineseRemainderTheorem as crt_thm
import ChineseRemainderCoprime as crt_coprime
import LagrangeTheorem as lagrange
import EulerTotient as euler
import EulerTheorem as euler_theorem
import SumOddNumbers as odd
import NicomachusSumCubes as nicomachus
import FibonacciSum as fib
import GcdFibonacci as gcd_fib
import LegendreFormula as legendre
import EuclidLemma as euclid_lemma
import GeometricSeries as geometric
import SumOfSquaresFormula as sos
import TriangularNumber as tri
import PythagoreanTriples as pyth_triples
import SqrtPrimeIrrational as sqrt_prime
import EuclideanDivision as euclidean_division
import MobiusInversion as mobius

say "=== Running Rean Test Suite ==="

// 1. Version and Info
say "[1/13] Checking Rean library version..."
set v to rean.version()
say "  Rean version: " + v

// 2. Euclid Theorem Translation
say "[2/13] Testing Euclid Theorem translation..."
set e_thm to euclid.get_theorem()
set e_trans to rean.translate_theorem(e_thm)
say "  Translation: " + e_trans

// 3. Pythagoras Theorem Translation
say "[3/13] Testing Pythagorean Theorem translation..."
set p_thm to pyth.get_theorem()
set p_trans to rean.translate_theorem(p_thm)
say "  Translation: " + p_trans

// 4. Irrationality of sqrt(2) Translation & Proof Walkthrough
say "[4/13] Testing irrationality of sqrt(2) translation..."
set s_thm to sqrt2.get_theorem()
set s_trans to rean.translate_theorem(s_thm)
say "  Translation: " + s_trans
say rean.explain_proof(s_thm)

// 5. Finite Pigeonhole Principle Translation, Proof & AST Roundtrip
say "[5/13] Testing finite pigeonhole principle translation..."
set h_thm to pigeon.get_theorem()
set h_trans to rean.translate_theorem(h_thm)
say "  Translation: " + h_trans
say rean.explain_proof(h_thm)
set h_roundtrip to pigeon.verify_roundtrip()
say "  AST roundtrip: " + h_roundtrip.reason

// 6. Binomial Expansion Identity Translation, Proof & AST Roundtrip
say "[6/13] Testing binomial expansion identity translation..."
set b_thm to binomial.get_theorem()
set b_trans to rean.translate_theorem(b_thm)
say "  Translation: " + b_trans
say rean.explain_proof(b_thm)
set b_roundtrip to binomial.verify_roundtrip()
say "  AST roundtrip: " + b_roundtrip.reason

// 7. Cauchy-Schwarz Inequality Translation, Proof & AST Roundtrip
say "[7/13] Testing Cauchy-Schwarz inequality translation..."
set c_thm to cauchy.get_theorem()
set c_trans to rean.translate_theorem(c_thm)
say "  Translation: " + c_trans
say rean.explain_proof(c_thm)
set c_roundtrip to cauchy.verify_roundtrip()
say "  AST roundtrip: " + c_roundtrip.reason

// 7b. Finite-dimensional Cauchy-Schwarz Inequality translator
say "[7b/15] Testing finite-dimensional Cauchy-Schwarz inequality translator..."
set csi_thm to csi.get_theorem()
set csi_trans to rean.translate_theorem(csi_thm)
say "  Translation: " + csi_trans
say rean.explain_proof(csi_thm)
set csi_sums to csi.build_finite_sums([0, 1, 2])
expect csi_sums.ok to be yes
expect csi_sums.length to be 3
expect csi_sums.left.kind to be "pow"
expect csi_sums.left.base.domain.name to be "{0, 1, 2}"
expect csi_sums.bounds.lower to be 0
expect csi_sums.bounds.upper to be 2
expect length(csi_sums.index_bounds) to be 3
expect csi_sums.index_bounds[0].index to be 0
expect csi_sums.index_bounds[0].valid to be yes
expect csi_sums.index_bounds[2].index to be 2
expect csi_sums.statement.kind to be "less_than_or_equal"
set csi_ranged to csi.build_finite_sums([2, 5, 9])
expect csi_ranged.bounds.lower to be 2
expect csi_ranged.bounds.upper to be 9
expect csi_ranged.index_bounds[0].index to be 2
expect csi_ranged.index_bounds[2].index to be 9
set csi_roundtrip to csi.verify_roundtrip()
say "  AST roundtrip: " + csi_roundtrip.reason
expect csi_roundtrip.ok to be yes
set csi_audit to rean.audit(csi_thm)
expect csi_audit.sound to be yes

// Edge-case hardening: out-of-domain indices, duplicates, injection, and
// complete error records are all exercised by the documented gate.
set csi_negative to csi.get_index_bounds([-5])
expect csi_negative.ok to be no
expect contains(csi_negative.error, "nonnegative integer") to be yes
set csi_fractional to csi.build_finite_sums([1, 2.5])
expect csi_fractional.ok to be no
set csi_duplicate to csi.build_finite_sums([5, 5, 5])
expect csi_duplicate.ok to be yes
expect csi_duplicate.left.base.domain.name to be "[5, 5, 5]"
expect contains(csi_duplicate.left.base.domain.name, "{") to be no
set csi_payload to "0} of u i ^ 2) * (sum over i in {1"
set csi_injected to csi.build_finite_sums([csi_payload])
expect csi_injected.ok to be no
expect contains(csi_injected.error, "nonnegative integer") to be yes
expect csi_injected.left is nothing to be yes
expect csi_injected.statement is nothing to be yes
expect csi._index_domain_name([csi_payload]) to be "{}"
expect csi._join_values([csi_payload]) to be ""
set csi_injected_domain to { kind: "const", name: "{0} of u i ^ 2) * (sum over i in {1" }
set csi_injected_sum to { kind: "finset_sum", binder: "i", domain: csi_injected_domain, body: { kind: "var", name: "u i" } }
expect rean.validate_ast(csi_injected_sum).valid to be no
expect contains(rean.validate_ast(csi_injected_sum).error, "finite numeric set") to be yes
set csi_injected_statement to { kind: "less_than_or_equal", left: csi_injected_sum, right: { kind: "const", name: "0" } }
set csi_injected_theorem to { kind: "theorem", name: "injected_theorem", params: [], statement: csi_injected_statement, proof_steps: [ { kind: "tactic_step", tactic: "rfl", explanation: "reflexivity" } ] }
expect rean.audit(csi_injected_theorem).sound to be no
set csi_range_domain to { kind: "const", name: "range n" }
set csi_range_sum to { kind: "finset_sum", binder: "k", domain: csi_range_domain, body: { kind: "var", name: "k" } }
expect rean.validate_ast(csi_range_sum).valid to be yes
set csi_multiset_domain to { kind: "const", name: "[5, 5, 5]" }
set csi_multiset_sum to { kind: "finset_sum", binder: "i", domain: csi_multiset_domain, body: { kind: "var", name: "u i" } }
expect rean.validate_ast(csi_multiset_sum).valid to be yes
set csi_good_var_domain to { kind: "var", name: "s" }
set csi_good_var_sum to { kind: "finset_sum", binder: "i", domain: csi_good_var_domain, body: { kind: "var", name: "u i" } }
expect rean.validate_ast(csi_good_var_sum).valid to be yes
set csi_bad_var_domain to { kind: "var", name: "s) * (sum over i in {1" }
set csi_bad_var_sum to { kind: "finset_sum", binder: "i", domain: csi_bad_var_domain, body: { kind: "var", name: "u i" } }
expect rean.validate_ast(csi_bad_var_sum).valid to be no
set csi_missing to csi.build_finite_sums(nothing)
expect csi_missing.ok to be no
expect is_list(csi_missing.index_bounds) to be yes
expect length(csi_missing.index_bounds) to be 0
expect csi_missing.bounds.lower to be 0
expect csi_missing.bounds.statement is nothing to be yes
expect is_list(csi_missing.hypotheses) to be yes
expect csi_missing.sum_u_sq is nothing to be yes
expect csi_missing.left is nothing to be yes
set csi_too_many to []
set csi_i to 0
while csi_i < 257
    set csi_too_many to push(csi_too_many, csi_i)
    set csi_i to csi_i + 1
end
set csi_overflow to csi.build_finite_sums(csi_too_many)
expect csi_overflow.ok to be no
expect contains(csi_overflow.error, "at most 256 entries") to be yes

// Source-presence checks only: the real kernel invocation is performed by
// ops-core/verify.sh, which compiles lean/cauchy_schwarz_inequality.lean.
set csi_lean_src to files_read("lean/cauchy_schwarz_inequality.lean")
expect contains(csi_lean_src, "theorem cauchy_schwarz_inequality") to be yes
expect contains(csi_lean_src, "#print axioms cauchy_schwarz_inequality") to be yes
expect contains(csi_lean_src, "Lean.collectAxioms") to be yes
expect contains(csi_lean_src, "unexpected axioms") to be yes
expect contains(csi_lean_src, "sorry") to be no
expect contains(csi_lean_src, "admit") to be no
set csi_toolchain to files_read("lean-toolchain")
expect contains(csi_toolchain, "leanprover/lean4:v4.36.0") to be yes
set csi_manifest to files_read("rb.toml")
expect contains(csi_manifest, "target_version = \"4.36.0\"") to be yes

// 8. Chinese Remainder Theorem Translation, Proof & AST Roundtrip
say "[8/13] Testing Chinese Remainder Theorem translation..."
set r_thm to crt.get_theorem()
set r_trans to rean.translate_theorem(r_thm)
say "  Translation: " + r_trans
say rean.explain_proof(r_thm)
set r_roundtrip to crt.verify_roundtrip()
say "  AST roundtrip: " + r_roundtrip.reason

// 8b. Constructive Chinese Remainder Theorem: Bezout witness & uniqueness
say "[8b/15] Testing constructive Chinese Remainder Theorem..."
set crt_thm_existence to crt_thm.get_theorem()
set crt_thm_trans to rean.translate_theorem(crt_thm_existence)
say "  Translation: " + crt_thm_trans
say rean.explain_proof(crt_thm_existence)
set crt_thm_roundtrip to crt_thm.verify_roundtrip()
say "  AST roundtrip: " + crt_thm_roundtrip.reason
set crt_thm_uniqueness to crt_thm.get_uniqueness_theorem()
set crt_thm_unique_trans to rean.translate_theorem(crt_thm_uniqueness)
say "  Uniqueness translation: " + crt_thm_unique_trans
set crt_thm_unique_roundtrip to crt_thm.verify_uniqueness_roundtrip()
say "  Uniqueness AST roundtrip: " + crt_thm_unique_roundtrip.reason

expect crt_thm_existence.name to be "chinese_remainder_theorem"
expect crt_thm_existence.params[0] to be "m : Nat"
expect crt_thm_existence.params[1] to be "n : Nat"
expect crt_thm_existence.params[2] to be "a : Nat"
expect crt_thm_existence.params[3] to be "b : Nat"
expect crt_thm_existence.params[4] to be "h : m.Coprime n"
expect crt_thm_existence.statement.kind to be "forall"
expect crt_thm_existence.statement.body.body.body.body.conclusion.kind to be "exists"
expect crt_thm_existence.statement.body.body.body.body.conclusion.body.right.args[2] to be "n"

set crt_thm_steps to crt_thm.get_construction_steps()
expect is_list(crt_thm_steps) to be yes
expect length(crt_thm_steps) to be 4
expect contains(crt_thm_steps[1].tactic, "bezout m n") to be yes
expect contains(crt_thm_steps[2].tactic, "a * n * v + b * m * u") to be yes

set crt_thm_witness to crt_thm.get_witness()
expect crt_thm_witness.kind to be "equals"
expect contains(crt_thm_witness.right.name, "a * n * v") to be yes
expect contains(crt_thm_witness.right.name, "b * m * u") to be yes
set crt_thm_reduced to crt_thm.get_reduced_witness()
expect contains(crt_thm_reduced.right.name, "% (m * n)") to be yes

expect crt_thm_uniqueness.name to be "chinese_remainder_theorem_unique"
expect crt_thm_uniqueness.params[4] to be "x : Nat"
expect crt_thm_uniqueness.params[5] to be "y : Nat"
expect crt_thm_uniqueness.params[6] to be "h : m.Coprime n"
expect crt_thm_uniqueness.statement.kind to be "forall"
set crt_thm_unique_implication to crt_thm_uniqueness.statement.body.body.body.body.body.body
expect crt_thm_unique_implication.kind to be "implies"
expect crt_thm_unique_implication.premise.kind to be "predicate"
expect crt_thm_unique_implication.premise.name to be "Coprime"
expect crt_thm_unique_implication.conclusion.conclusion.conclusion.kind to be "equals"
expect crt_thm_unique_implication.conclusion.conclusion.conclusion.left.name to be "x % (m * n)"
expect crt_thm_unique_implication.conclusion.conclusion.conclusion.right.name to be "y % (m * n)"

expect crt_thm_existence.kind to be "theorem"
expect is_list(crt_thm_existence.proof_steps) to be yes
expect length(crt_thm_existence.proof_steps) to be 10
expect crt_thm_existence.proof_steps[0].tactic to be "intro m n a b h"
expect crt_thm_existence.proof_steps[1].tactic to be "have hg : Nat.gcd m n = 1 := h"
expect contains(crt_thm_existence.proof_steps[2].tactic, "by_cases hm0") to be yes
expect contains(crt_thm_existence.proof_steps[3].tactic, "by_cases hn0") to be yes
expect crt_thm_existence.proof_steps[4].tactic to be "obtain ⟨u, v, huv⟩ := bezout m n hg"
expect crt_thm_existence.proof_steps[5].tactic to be "let X : Int := a * n * v + b * m * u"
expect crt_thm_existence.proof_steps[6].tactic to be "let N : Nat := m * n"
expect crt_thm_existence.proof_steps[7].tactic to be "refine ⟨crtWitness m n a b u v, ?_, ?_⟩"
expect contains(crt_thm_existence.proof_steps[8].tactic, "X - a = m *") to be yes
expect contains(crt_thm_existence.proof_steps[9].tactic, "X - b = n *") to be yes

expect crt_thm_uniqueness.kind to be "theorem"
expect is_list(crt_thm_uniqueness.proof_steps) to be yes
expect length(crt_thm_uniqueness.proof_steps) to be 14
expect crt_thm_uniqueness.proof_steps[0].tactic to be "intro m n a b x y h hx hy"
expect crt_thm_uniqueness.proof_steps[1].tactic to be "have hg : Nat.gcd m n = 1 := h"
expect contains(crt_thm_uniqueness.proof_steps[10].tactic, "have hint :") to be yes
expect crt_thm_uniqueness.proof_steps[13].tactic to be "exact hint"

expect crt_thm_unique_implication.conclusion.premise.left.args[1] to be "a"
expect crt_thm_unique_implication.conclusion.premise.right.args[0] to be "x"
expect crt_thm_unique_implication.conclusion.premise.right.args[1] to be "b"
expect crt_thm_unique_implication.conclusion.premise.right.args[2] to be "n"
expect crt_thm_unique_implication.conclusion.conclusion.premise.left.args[0] to be "y"
expect crt_thm_unique_implication.conclusion.conclusion.premise.left.args[1] to be "a"
expect crt_thm_unique_implication.conclusion.conclusion.premise.right.args[1] to be "b"

set crt_thm_statement to crt_thm.get_statement()
expect rean.serialize_ast(crt_thm_statement) to be rean.serialize_ast(crt_thm_existence.statement)
set crt_thm_unique_statement to crt_thm.get_uniqueness_statement()
expect rean.serialize_ast(crt_thm_unique_statement) to be rean.serialize_ast(crt_thm_uniqueness.statement)
expect crt_thm_roundtrip.text to be rean.serialize_ast(crt_thm_existence.statement)
expect crt_thm_unique_roundtrip.text to be rean.serialize_ast(crt_thm_uniqueness.statement)

// 8c. Chinese Remainder Theorem for Coprime Moduli: Bezout witness, checks, uniqueness
say "[8c/16] Testing Chinese Remainder Theorem for coprime moduli..."
set crt_coprime_thm to crt_coprime.get_theorem()
set crt_coprime_trans to rean.translate_theorem(crt_coprime_thm)
say "  Translation: " + crt_coprime_trans
say rean.explain_proof(crt_coprime_thm)
set crt_coprime_roundtrip to crt_coprime.verify_roundtrip()
say "  AST roundtrip: " + crt_coprime_roundtrip.reason
set crt_coprime_unique to crt_coprime.get_uniqueness_theorem()
set crt_coprime_unique_trans to rean.translate_theorem(crt_coprime_unique)
say "  Uniqueness translation: " + crt_coprime_unique_trans
set crt_coprime_unique_roundtrip to crt_coprime.verify_uniqueness_roundtrip()
say "  Uniqueness AST roundtrip: " + crt_coprime_unique_roundtrip.reason

expect crt_coprime_thm.name to be "chinese_remainder_coprime"
expect crt_coprime_thm.params[0] to be "m : Nat"
expect crt_coprime_thm.params[1] to be "n : Nat"
expect crt_coprime_thm.params[2] to be "a : Nat"
expect crt_coprime_thm.params[3] to be "b : Nat"
expect crt_coprime_thm.params[4] to be "h : m.Coprime n"
expect crt_coprime_thm.statement.kind to be "forall"
expect crt_coprime_thm.statement.body.body.body.body.conclusion.kind to be "exists"
expect crt_coprime_thm.statement.body.body.body.body.conclusion.body.right.args[2] to be "n"
expect length(crt_coprime_thm.proof_steps) to be 10
expect crt_coprime_thm.proof_steps[0].tactic to be "intro m n a b h"
expect crt_coprime_thm.proof_steps[4].tactic to be "obtain ⟨u, v, huv⟩ := bezout m n hg"
expect contains(crt_coprime_thm.proof_steps[7].tactic, "crtCoprimeWitness m n a b u v") to be yes

set crt_coprime_witness to crt_coprime.get_witness()
expect crt_coprime_witness.kind to be "equals"
expect contains(crt_coprime_witness.right.name, "a * n * v") to be yes
expect contains(crt_coprime_witness.right.name, "b * m * u") to be yes
set crt_coprime_reduced to crt_coprime.get_reduced_witness()
expect contains(crt_coprime_reduced.right.name, "% (m * n)") to be yes
set crt_coprime_bezout to crt_coprime.get_bezout_identity()
expect crt_coprime_bezout.kind to be "equals"
expect crt_coprime_bezout.right.name to be "1"

set crt_coprime_checked to crt_coprime.check_witness(3, 5, 2, 3, 2, -1)
expect crt_coprime_checked.ok to be yes
expect crt_coprime_checked.x to be 8
expect crt_coprime_checked.product to be 15
expect crt_coprime_checked.left_remainder to be 2
expect crt_coprime_checked.right_remainder to be 3
set crt_coprime_worked to crt_coprime.get_worked_example()
expect crt_coprime_worked.ok to be yes
expect crt_coprime_worked.x to be 8
set crt_coprime_second to crt_coprime.check_witness(4, 9, 1, 7, -2, 1)
expect crt_coprime_second.ok to be yes
expect crt_coprime_second.x to be 25

// Edge-case hardening: degenerate moduli, non-coprime pairs, bogus Bezout
// coefficients, >2^53 witnesses, and malformed input all return structured
// records instead of crashing or silently returning wrong mathematics.
set crt_coprime_zero_m to crt_coprime.check_witness(0, 1, 5, 7, 0, 1)
expect crt_coprime_zero_m.ok to be yes
expect crt_coprime_zero_m.x to be 5
expect crt_coprime_zero_m.product to be 0
expect crt_coprime_zero_m.left_remainder to be 5
expect crt_coprime_zero_m.right_remainder to be 0
set crt_coprime_zero_n to crt_coprime.check_witness(1, 0, 5, 7, 1, 0)
expect crt_coprime_zero_n.ok to be yes
expect crt_coprime_zero_n.x to be 7
expect crt_coprime_zero_n.product to be 0
set crt_coprime_bad_degenerate to crt_coprime.check_witness(0, 2, 5, 7, 0, 1)
expect crt_coprime_bad_degenerate.ok to be no
expect contains(crt_coprime_bad_degenerate.error, "coprime") to be yes

set crt_coprime_non_coprime to crt_coprime.check_witness(2, 4, 0, 0, 0, 0)
expect crt_coprime_non_coprime.ok to be no
expect contains(crt_coprime_non_coprime.error, "coprime") to be yes
expect crt_coprime_non_coprime.x is nothing to be yes
set crt_coprime_non_bezout to crt_coprime.check_witness(3, 5, 2, 3, 0, 0)
expect crt_coprime_non_bezout.ok to be no
expect contains(crt_coprime_non_bezout.error, "Bezout") to be yes
expect crt_coprime_non_bezout.product is nothing to be yes

set crt_coprime_too_large to crt_coprime.check_witness(1000000007, 1000000009, 1, 1, 500000004, -500000003)
expect crt_coprime_too_large.ok to be no
expect contains(crt_coprime_too_large.error, "exact integer range") to be yes
expect crt_coprime_too_large.x is nothing to be yes
set crt_coprime_boundary to crt_coprime.check_witness(9007199254740991, 1, 5, 7, 0, 1)
expect crt_coprime_boundary.ok to be yes
expect crt_coprime_boundary.x to be 5
expect crt_coprime_boundary.product to be 9007199254740991
set crt_coprime_large_intermediate to crt_coprime.check_witness(3, 5, 9007199254740991, 3, 2, -1)
expect crt_coprime_large_intermediate.ok to be yes
expect crt_coprime_large_intermediate.error to be ""
expect crt_coprime_large_intermediate.x to be 13
expect crt_coprime_large_intermediate.product to be 15
expect crt_coprime_large_intermediate.left_remainder to be 1
expect crt_coprime_large_intermediate.right_remainder to be 3
set crt_coprime_large_coefficients to crt_coprime.check_witness(3, 5, 2, 3, 9007199254740987, -5404319552844592)
expect crt_coprime_large_coefficients.ok to be yes
expect crt_coprime_large_coefficients.x to be 8
expect crt_coprime_large_coefficients.product to be 15
set crt_coprime_bad_large_coefficients to crt_coprime.check_witness(3, 5, 2, 3, 9007199254740987, -5404319552844593)
expect crt_coprime_bad_large_coefficients.ok to be no
expect contains(crt_coprime_bad_large_coefficients.error, "Bezout") to be yes
expect crt_coprime_bad_large_coefficients.x is nothing to be yes

set crt_coprime_text_input to crt_coprime.check_witness("3", 5, 2, 3, 2, -1)
expect crt_coprime_text_input.ok to be no
expect contains(crt_coprime_text_input.error, "numbers") to be yes
expect crt_coprime_text_input.x is nothing to be yes
set crt_coprime_nil_input to crt_coprime.check_witness(nothing, 5, 2, 3, 2, -1)
expect crt_coprime_nil_input.ok to be no
expect contains(crt_coprime_nil_input.error, "numbers") to be yes
set crt_coprime_fractional to crt_coprime.check_witness(3.5, 5, 2, 3, 2, -1)
expect crt_coprime_fractional.ok to be no
expect contains(crt_coprime_fractional.error, "integers") to be yes
set crt_coprime_negative to crt_coprime.check_witness(-3, 5, 2, 3, 2, -1)
expect crt_coprime_negative.ok to be no
expect contains(crt_coprime_negative.error, "nonnegative") to be yes
set crt_coprime_boolean_input to crt_coprime.check_witness(yes, 5, 2, 3, 2, -1)
expect crt_coprime_boolean_input.ok to be no
expect contains(crt_coprime_boolean_input.error, "numbers") to be yes
set crt_coprime_list_input to crt_coprime.check_witness([3], 5, 2, 3, 2, -1)
expect crt_coprime_list_input.ok to be no
expect contains(crt_coprime_list_input.error, "numbers") to be yes
set crt_coprime_record_input to crt_coprime.check_witness({ value: 3 }, 5, 2, 3, 2, -1)
expect crt_coprime_record_input.ok to be no
expect contains(crt_coprime_record_input.error, "numbers") to be yes
set crt_coprime_unicode_input to crt_coprime.check_witness("３", 5, 2, 3, 2, -1)
expect crt_coprime_unicode_input.ok to be no
expect contains(crt_coprime_unicode_input.error, "numbers") to be yes
set crt_coprime_large_u to crt_coprime.check_witness(3, 5, 2, 3, 9007199254740992, -1)
expect crt_coprime_large_u.ok to be no
expect contains(crt_coprime_large_u.error, "exact integer range") to be yes
set crt_coprime_large_v to crt_coprime.check_witness(3, 5, 2, 3, 2, -9007199254740992)
expect crt_coprime_large_v.ok to be no
expect contains(crt_coprime_large_v.error, "exact integer range") to be yes

expect crt_coprime_unique.name to be "chinese_remainder_coprime_unique"
expect crt_coprime_unique.params[6] to be "h : m.Coprime n"
expect crt_coprime_unique.params[7] to be "hx : x % m = a % m ∧ x % n = b % n"
expect crt_coprime_unique.params[8] to be "hy : y % m = a % m ∧ y % n = b % n"
expect length(crt_coprime_unique.proof_steps) to be 14
set crt_coprime_unique_conclusion to crt_coprime_unique.statement.body.body.body.body.body.body.conclusion.conclusion.conclusion
expect crt_coprime_unique_conclusion.kind to be "equals"
expect crt_coprime_unique_conclusion.left.name to be "x % (m * n)"
expect crt_coprime_unique_conclusion.right.name to be "y % (m * n)"

expect crt_coprime_roundtrip.ok to be yes
expect crt_coprime_unique_roundtrip.ok to be yes
expect rean.verify_roundtrip_ast(crt_coprime_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(crt_coprime_unique.statement).ok to be yes
expect rean.audit(crt_coprime_thm).sound to be yes
expect rean.audit(crt_coprime_unique).sound to be yes
expect contains(crt_coprime_trans, "chinese_remainder_coprime") to be yes
expect contains(crt_coprime_trans, "m and n are coprime") to be yes
expect contains(crt_coprime_trans, "x is congruent to a modulo m") to be yes
expect contains(crt_coprime_trans, "x is congruent to b modulo n") to be yes
expect contains(crt_coprime_unique_trans, "x % (m * n) is equal to y % (m * n)") to be yes

set crt_coprime_lean_src to files_read("lean/chinese_remainder_coprime.lean")
expect contains(crt_coprime_lean_src, "theorem chinese_remainder_coprime") to be yes
expect contains(crt_coprime_lean_src, "theorem chinese_remainder_coprime_unique") to be yes
expect contains(crt_coprime_lean_src, "def crtCoprimeWitness") to be yes
expect contains(crt_coprime_lean_src, "bezout") to be yes
expect contains(crt_coprime_lean_src, "Nat.Coprime") to be yes
expect contains(crt_coprime_lean_src, "#print axioms chinese_remainder_coprime") to be yes
expect contains(crt_coprime_lean_src, "#print axioms chinese_remainder_coprime_unique") to be yes
expect contains(crt_coprime_lean_src, "Lean.collectAxioms") to be yes
expect contains(crt_coprime_lean_src, "run_cmd do") to be yes
expect contains(crt_coprime_lean_src, "allowed.contains ax") to be yes
expect contains(crt_coprime_lean_src, "unexpected axioms") to be yes
expect contains(crt_coprime_lean_src, "sorry") to be no
expect contains(crt_coprime_lean_src, "admit") to be no
expect contains(crt_coprime_lean_src, "sorryAx") to be no
expect files_read("modules/ChineseRemainderCoprime.rb") to be files_read("theorems/chinese_remainder_coprime.rb")

// 9. Lagrange Subgroup Index Theorem Translation, Proof & AST Roundtrip
say "[9/13] Testing Lagrange subgroup index theorem translation..."
set l_thm to lagrange.get_theorem()
set l_trans to rean.translate_theorem(l_thm)
say "  Translation: " + l_trans
say rean.explain_proof(l_thm)
set l_roundtrip to lagrange.verify_roundtrip()
say "  AST roundtrip: " + l_roundtrip.reason

// 10. Euler Totient Divisor Sum Identity Translation, Proof & AST Roundtrip
say "[10/13] Testing Euler totient divisor sum identity translation..."
set euler_thm to euler.get_theorem()
set euler_trans to rean.translate_theorem(euler_thm)
say "  Translation: " + euler_trans
say rean.explain_proof(euler_thm)
set euler_roundtrip to euler.verify_roundtrip()
say "  AST roundtrip: " + euler_roundtrip.reason

// 10b. Euler's Theorem for Modular Exponentiation Translation, Proof & AST Roundtrip
say "[10b/16] Testing Euler's theorem for modular exponentiation..."
set euler_theorem_thm to euler_theorem.get_theorem()
set euler_theorem_trans to rean.translate_theorem(euler_theorem_thm)
say "  Translation: " + euler_theorem_trans
expect euler_theorem_trans to be "Theorem 'euler_theorem': for every natural number a, for every natural number n, if a and n are coprime, then if n is greater than 0, then a raised to the power the Euler totient of n is congruent to 1 modulo n holds"
expect contains(euler_theorem_trans, "<invalid") to be no
expect euler_theorem_thm.name to be "euler_theorem"
expect euler_theorem_thm.params[2] to be "hcop : Nat.Coprime a n"
expect euler_theorem_thm.params[3] to be "hn : 0 < n"
set et_forall_a to euler_theorem_thm.statement
expect et_forall_a.kind to be "forall"
expect et_forall_a.param to be "a"
set et_forall_n to et_forall_a.body
expect et_forall_n.kind to be "forall"
expect et_forall_n.param to be "n"
set et_coprime to et_forall_n.body.premise
expect et_coprime.kind to be "predicate"
expect et_coprime.name to be "Coprime"
expect et_coprime.args[0] to be "a"
expect et_coprime.args[1] to be "n"
set et_positive to et_forall_n.body.conclusion.premise
expect et_positive.kind to be "greater_than"
expect et_positive.left.name to be "n"
expect et_positive.right.name to be "0"
set et_conclusion to et_forall_n.body.conclusion.conclusion
expect et_conclusion.kind to be "predicate"
expect et_conclusion.name to be "ModEq"
expect et_conclusion.args[2].name to be "n"
expect et_conclusion.args[0].kind to be "pow"
expect et_conclusion.args[0].base.name to be "a"
expect et_conclusion.args[0].exponent.kind to be "app"
expect et_conclusion.args[0].exponent.fn.name to be "Nat.totient"
expect et_conclusion.args[0].exponent.arg.name to be "n"
expect et_conclusion.args[1].kind to be "const"
expect et_conclusion.args[1].name to be "1"
set euler_theorem_walk to rean.explain_proof(euler_theorem_thm)
expect contains(euler_theorem_walk, "reducedResidues") to be yes
expect contains(euler_theorem_walk, "mulIndex_mem") to be yes
expect contains(euler_theorem_walk, "mulIndex_inj") to be yes
expect contains(euler_theorem_walk, "hpermResidues") to be yes
expect contains(euler_theorem_walk, "residueProduct_coprime") to be yes
expect contains(euler_theorem_walk, "mod_eq_of_mul_mod_eq_left") to be yes
expect contains(euler_theorem_walk, "Q.E.D.") to be yes
set euler_theorem_audit to rean.audit(euler_theorem_thm)
expect euler_theorem_audit.sound to be yes
expect euler_theorem_audit.kernel_verified to be no
expect euler_theorem_audit.verification to be "structural"
set euler_theorem_statement_text to rean.serialize_ast(euler_theorem_thm.statement)
set euler_theorem_roundtrip to euler_theorem.verify_roundtrip()
say "  AST roundtrip: " + euler_theorem_roundtrip.reason
expect euler_theorem_roundtrip.ok to be yes
expect contains(euler_theorem_roundtrip.reason, "preserved") to be yes
expect rean.serialize_ast(euler_theorem_roundtrip.ast) to be euler_theorem_statement_text
expect rean.verify_roundtrip_ast(euler_theorem_thm.statement).ok to be yes
set euler_theorem_residues to euler_theorem.get_residue_list()
expect euler_theorem_residues.kind to be "app"
expect euler_theorem_residues.fn.name to be "reducedResidues"
expect euler_theorem_residues.arg.name to be "n"
expect rean.serialize_ast(euler_theorem_residues) to be rean.serialize_ast(rean.make_app(rean.make_const("reducedResidues"), rean.make_var("n")))
set euler_theorem_lean_src to files_read("lean/euler_theorem.lean")
expect contains(euler_theorem_lean_src, "theorem euler_theorem") to be yes
expect contains(euler_theorem_lean_src, "Nat.Coprime a n") to be yes
expect contains(euler_theorem_lean_src, "Nat.ModEq n (a ^ Nat.totient n) 1") to be yes
expect contains(euler_theorem_lean_src, "#print axioms euler_theorem") to be yes
expect contains(euler_theorem_lean_src, "Lean.collectAxioms") to be yes
expect contains(euler_theorem_lean_src, "unexpected axioms") to be yes
expect contains(euler_theorem_lean_src, "``EulerTheorem.euler_theorem") to be yes
expect contains(euler_theorem_lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
expect contains(euler_theorem_lean_src, "sorry") to be no
expect contains(euler_theorem_lean_src, "admit") to be no
expect contains(euler_theorem_lean_src, "sorryAx") to be no
expect contains(euler_theorem_lean_src, "native_decide") to be no
expect contains(euler_theorem_lean_src, "implemented_by") to be no
expect contains(euler_theorem_lean_src, "ofReduceBool") to be no
expect contains(euler_theorem_lean_src, "axiom ") to be no
expect contains(euler_theorem_lean_src, "constant ") to be no
expect contains(euler_theorem_lean_src, "opaque ") to be no
expect contains(euler_theorem_lean_src, "unsafe ") to be no
expect contains(euler_theorem_lean_src, "extern ") to be no
expect files_read("modules/EulerTheorem.rb") to be files_read("theorems/euler_theorem.rb")
expect files_read("src/lib.rb") to be files_read("modules/Rean.rb")

// Exact predicate arity is enforced in both validation and translation.
set euler_coprime_one to rean.validate_ast({ kind: "predicate", name: "Coprime", args: [{ kind: "var", name: "a" }] })
expect euler_coprime_one.valid to be no
expect contains(euler_coprime_one.error, "exactly 2") to be yes
set euler_coprime_three to rean.validate_ast({ kind: "predicate", name: "Coprime", args: [{ kind: "var", name: "a" }, { kind: "var", name: "n" }, { kind: "var", name: "x" }] })
expect euler_coprime_three.valid to be no
set euler_coprime_two to rean.validate_ast({ kind: "predicate", name: "Coprime", args: [{ kind: "var", name: "a" }, { kind: "var", name: "n" }] })
expect euler_coprime_two.valid to be yes
set euler_modeq_two to rean.validate_ast({ kind: "predicate", name: "ModEq", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }] })
expect euler_modeq_two.valid to be no
expect contains(euler_modeq_two.error, "exactly 3") to be yes
set euler_modeq_four to rean.validate_ast({ kind: "predicate", name: "ModEq", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }, { kind: "var", name: "n" }, { kind: "var", name: "x" }] })
expect euler_modeq_four.valid to be no
set euler_modeq_three to rean.validate_ast({ kind: "predicate", name: "ModEq", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }, { kind: "var", name: "n" }] })
expect euler_modeq_three.valid to be yes
set euler_prime_zero to rean.validate_ast({ kind: "predicate", name: "Prime", args: [] })
expect euler_prime_zero.valid to be no
set euler_prime_two to rean.validate_ast({ kind: "predicate", name: "Prime", args: [{ kind: "var", name: "p" }, { kind: "var", name: "q" }] })
expect euler_prime_two.valid to be no
set euler_prime_one to rean.validate_ast({ kind: "predicate", name: "Prime", args: [{ kind: "var", name: "p" }] })
expect euler_prime_one.valid to be yes
set euler_prime_target to rean.validate_ast({ kind: "predicate", name: "Prime", target: "p" })
expect euler_prime_target.valid to be yes
set euler_irrational_target to rean.validate_ast({ kind: "predicate", name: "Irrational", target: "Real.sqrt 2" })
expect euler_irrational_target.valid to be yes
set euler_irrational_two to rean.validate_ast({ kind: "predicate", name: "Irrational", args: [{ kind: "var", name: "x" }, { kind: "var", name: "y" }] })
expect euler_irrational_two.valid to be no
set euler_even_two to rean.validate_ast({ kind: "predicate", name: "Even", args: [{ kind: "var", name: "x" }, { kind: "var", name: "y" }] })
expect euler_even_two.valid to be no
set euler_odd_zero to rean.validate_ast({ kind: "predicate", name: "Odd", args: [] })
expect euler_odd_zero.valid to be no
set euler_triangle_two to rean.validate_ast({ kind: "predicate", name: "IsRightTriangle", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }] })
expect euler_triangle_two.valid to be no
set euler_triangle_three to rean.validate_ast({ kind: "predicate", name: "IsRightTriangle", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }, { kind: "var", name: "c" }] })
expect euler_triangle_three.valid to be yes
set euler_triangle_abc to rean.validate_ast({ kind: "predicate", name: "IsRightTriangle", a: "a", b: "b", c: "c" })
expect euler_triangle_abc.valid to be yes
set euler_coprime_bad_text to rean.translate({ kind: "predicate", name: "Coprime", args: [{ kind: "var", name: "a" }] })
expect contains(euler_coprime_bad_text, "<invalid Coprime") to be yes
expect contains(euler_coprime_bad_text, "are coprime") to be no
set euler_modeq_bad_text to rean.translate({ kind: "predicate", name: "ModEq", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }] })
expect contains(euler_modeq_bad_text, "<invalid ModEq") to be yes
expect contains(euler_modeq_bad_text, "is congruent to") to be no
set euler_prime_bad_text to rean.translate({ kind: "predicate", name: "Prime", args: [] })
expect contains(euler_prime_bad_text, "<invalid Prime") to be yes
expect contains(euler_prime_bad_text, "is a prime number") to be no
set euler_triangle_bad_text to rean.translate({ kind: "predicate", name: "IsRightTriangle", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }] })
expect contains(euler_triangle_bad_text, "<invalid IsRightTriangle") to be yes
expect contains(euler_triangle_bad_text, "forms a right triangle") to be no
set euler_malformed_statement to { kind: "forall", param: "a", type: "Nat", body: { kind: "predicate", name: "Coprime", args: [{ kind: "var", name: "a" }] } }
set euler_malformed_thm to { kind: "theorem", name: "malformed_coprime", params: [], statement: euler_malformed_statement, proof_steps: [{ kind: "tactic_step", tactic: "intro a", explanation: "Fix a." }] }
expect rean.audit(euler_malformed_thm).sound to be no

// 11. Sum of First n Odd Numbers Translation, Proof & AST Roundtrip
say "[11/13] Testing sum of first n odd numbers translation..."
set odd_thm to odd.get_theorem()
set odd_trans to rean.translate_theorem(odd_thm)
say "  Translation: " + odd_trans
say rean.explain_proof(odd_thm)
set odd_roundtrip to odd.verify_roundtrip()
say "  AST roundtrip: " + odd_roundtrip.reason

// 11b. Nicomachus's Theorem (Sum of Cubes) Translation, Proof & AST Roundtrip
say "[11b/16] Testing Nicomachus's sum-of-cubes theorem..."
set nicomachus_thm to nicomachus.get_theorem()
set nicomachus_trans to rean.translate_theorem(nicomachus_thm)
say "  Translation: " + nicomachus_trans
expect nicomachus_trans to be "Theorem 'nicomachus_sum_cubes': for every natural number n, the sum over i in range n of i cubed is equal to the square of (the sum over i in range n of i) holds"
expect contains(nicomachus_trans, "the sum over i in range n of i squared") to be no
say rean.explain_proof(nicomachus_thm)
set nicomachus_roundtrip to nicomachus.verify_roundtrip()
say "  AST roundtrip: " + nicomachus_roundtrip.reason
expect nicomachus_roundtrip.ok to be yes
expect nicomachus.get_statement().kind to be "forall"
expect nicomachus.get_cube_sum().kind to be "sum_range"
expect nicomachus.get_cube_sum().body.kind to be "pow"
expect nicomachus.get_cube_sum().body.exponent.name to be "3"
expect nicomachus.get_tri_sum().body.name to be "i"
set nicomachus_closed_form to nicomachus.get_closed_form()
expect nicomachus_closed_form.right.right.kind to be "sub"
expect nicomachus_closed_form.right.right.left.name to be "n"
expect nicomachus_closed_form.right.right.right.name to be "1"
set nicomachus_closed_text to rean.translate(nicomachus_closed_form)
expect nicomachus_closed_text to be "2 multiplied by the sum over i in range n of i is equal to n multiplied by (n minus 1)"
expect contains(nicomachus_closed_text, "n multiplied by n minus 1") to be no
set nicomachus_sub_check to rean.validate_ast({ kind: "sub", left: { kind: "var", name: "n" }, right: { kind: "const", name: "1" } })
expect nicomachus_sub_check.valid to be yes
set nicomachus_bad_sub to rean.validate_ast({ kind: "sub", left: { kind: "var", name: "n" } })
expect nicomachus_bad_sub.valid to be no
set nicomachus_lemmas to nicomachus.get_lemmas()
expect length(nicomachus_lemmas) to be 5
expect contains(nicomachus_lemmas[2].tactic, "double_triSum_succ") to be yes
expect contains(nicomachus_lemmas[4].tactic, "nicomachus_step") to be yes

// 12. Sum of First n Fibonacci Numbers Translation, Proof & AST Roundtrip
say "[12/15] Testing sum of first n Fibonacci numbers translation..."
set fib_thm to fib.get_theorem()
set fib_trans to rean.translate_theorem(fib_thm)
say "  Translation: " + fib_trans
say rean.explain_proof(fib_thm)
set fib_roundtrip to fib.verify_roundtrip()
say "  AST roundtrip: " + fib_roundtrip.reason

// 12b. GCD of Fibonacci Numbers Translation, Proof & AST Roundtrip
say "[12b/16] Testing gcd of Fibonacci numbers translation..."
set gcd_fib_thm to gcd_fib.get_theorem()
set gcd_fib_trans to rean.translate_theorem(gcd_fib_thm)
say "  Translation: " + gcd_fib_trans
say rean.explain_proof(gcd_fib_thm)
set gcd_fib_roundtrip to gcd_fib.verify_roundtrip()
say "  AST roundtrip: " + gcd_fib_roundtrip.reason
set gcd_fib_lemmas to gcd_fib.get_lemmas()
expect length(gcd_fib_lemmas) to be 5
set gcd_fib_def to gcd_fib.get_fib_definition()
expect gcd_fib_def.sequence to be "fib"
expect length(gcd_fib_def.equations) to be 3

// 13. Legendre's Formula Translation, Proof & AST Roundtrip
say "[13/15] Testing Legendre's formula for the prime valuation of factorials..."
set legendre_thm to legendre.get_theorem()
set legendre_trans to rean.translate_theorem(legendre_thm)
say "  Translation: " + legendre_trans
say rean.explain_proof(legendre_thm)
set legendre_roundtrip to legendre.verify_roundtrip()
say "  AST roundtrip: " + legendre_roundtrip.reason

// 13b. Euclid's Lemma Translation, Proof & AST Roundtrip
say "[13b/15] Testing Euclid's lemma translation..."
set euclid_lemma_thm to euclid_lemma.get_theorem()
set euclid_lemma_trans to rean.translate_theorem(euclid_lemma_thm)
say "  Translation: " + euclid_lemma_trans
say rean.explain_proof(euclid_lemma_thm)
set euclid_lemma_roundtrip to euclid_lemma.verify_roundtrip()
say "  AST roundtrip: " + euclid_lemma_roundtrip.reason

set euclid_lemma_imports to euclid_lemma.get_imports()
expect is_list(euclid_lemma_imports) to be yes
expect length(euclid_lemma_imports) to be 4
expect contains(euclid_lemma_imports[0], "Init.Data.Nat.Gcd") to be yes
expect contains(euclid_lemma_imports[1], "Init.Data.Nat.Coprime") to be yes
expect euclid_lemma_imports[2] to be "Nat.Prime"
expect euclid_lemma_imports[3] to be "Nat.Coprime.dvd_of_dvd_mul_left"

// 13c. Finite Geometric Series Translation, Proof & AST Roundtrip
say "[13c/16] Testing finite geometric series formula..."
set geometric_thm to geometric.get_theorem()
set geometric_trans to rean.translate_theorem(geometric_thm)
say "  Translation: " + geometric_trans
say rean.explain_proof(geometric_thm)
set geometric_roundtrip to geometric.verify_roundtrip()
say "  AST roundtrip: " + geometric_roundtrip.reason

set geometric_ratio_thm to geometric.get_ratio_theorem()
set geometric_ratio_trans to rean.translate_theorem(geometric_ratio_thm)
say "  Ratio translation: " + geometric_ratio_trans
say rean.explain_proof(geometric_ratio_thm)
set geometric_ratio_roundtrip to geometric.verify_roundtrip()
say "  AST roundtrip: " + geometric_ratio_roundtrip.reason

set geometric_sum to geometric.get_geometric_sum()
expect geometric_sum.kind to be "sum_range"
expect geometric_sum.binder to be "i"
expect geometric_sum.domain.name to be "range n"
expect geometric_sum.body.kind to be "pow"
expect geometric_sum.body.base.name to be "q"
expect geometric_sum.body.exponent.name to be "i"

set geometric_lemmas to geometric.get_lemmas()
expect is_list(geometric_lemmas) to be yes
expect length(geometric_lemmas) to be 2
expect geometric_lemmas[0].kind to be "tactic_step"
expect contains(geometric_lemmas[0].tactic, "geomSum_succ") to be yes
expect geometric_lemmas[1].kind to be "tactic_step"
expect contains(geometric_lemmas[1].tactic, "pow_succ_reusable") to be yes
expect contains(geometric_lemmas[1].explanation, "pow_succ_reusable") to be yes

// 13d. Sum of the First n Squares Formula Translation, Proof & AST Roundtrip
say "[13d/16] Testing sum of the first n squares formula..."
set sos_thm to sos.get_theorem()
set sos_trans to rean.translate_theorem(sos_thm)
say "  Translation: " + sos_trans
say rean.explain_proof(sos_thm)
set sos_roundtrip to sos.verify_roundtrip()
say "  AST roundtrip: " + sos_roundtrip.reason

set sos_div_thm to sos.get_division_theorem()
set sos_div_trans to rean.translate_theorem(sos_div_thm)
say "  Division translation: " + sos_div_trans
say rean.explain_proof(sos_div_thm)

set sos_sum to sos.get_sum_sq_definition()
expect sos_sum.kind to be "sum_range"
expect sos_sum.binder to be "i"
expect sos_sum.domain.name to be "range n"
expect sos_sum.body.kind to be "pow"
expect sos_sum.body.base.name to be "i + 1"
expect sos_sum.body.exponent.name to be "2"

set sos_successor to sos.get_successor_polynomial_identity()
expect sos_successor.kind to be "equals"
expect sos_successor.left.name to be "n * (n + 1) * (2 * n + 1) + 6 * (n + 1) ^ 2"
expect sos_successor.right.name to be "(n + 1) * ((n + 1) + 1) * (2 * (n + 1) + 1)"

set sos_nodes to sos.get_normalization_nodes()
expect is_list(sos_nodes) to be yes
expect length(sos_nodes) to be 2
expect sos_nodes[0].kind to be "equals"
expect sos_nodes[0].right.name to be "2 * n ^ 3 + 9 * n ^ 2 + 13 * n + 6"
expect sos_nodes[1].right.name to be "2 * n ^ 3 + 9 * n ^ 2 + 13 * n + 6"
set sos_poly_roundtrip to sos.verify_polynomial_roundtrip()
expect sos_poly_roundtrip.ok to be yes
say "  Cubic polynomial roundtrip: " + sos_poly_roundtrip.reason

set sos_lemmas to sos.get_lemmas()
expect is_list(sos_lemmas) to be yes
expect length(sos_lemmas) to be 2
expect contains(sos_lemmas[0].tactic, "sumSq_succ") to be yes
expect contains(sos_lemmas[1].tactic, "ring_nf") to be yes

// 13d-bis. Sum-of-squares adversarial/negative hardening
set sos_bad_name to { kind: "theorem", name: "evil\nQ.E.D.", params: sos_thm.params, statement: sos_thm.statement, proof_steps: sos_thm.proof_steps }
expect rean.audit(sos_bad_name).sound to be no
set sos_missing_statement to { kind: "theorem", name: "sum_of_squares_formula", params: sos_thm.params, statement: nothing, proof_steps: sos_thm.proof_steps }
expect rean.audit(sos_missing_statement).sound to be no
set sos_missing_proof to { kind: "theorem", name: "sum_of_squares_formula", params: sos_thm.params, statement: sos_thm.statement, proof_steps: [] }
expect rean.audit(sos_missing_proof).sound to be no
set sos_sorry_thm to { kind: "theorem", name: "sum_of_squares_formula", params: sos_thm.params, statement: sos_thm.statement, proof_steps: [ { kind: "tactic_step", tactic: "sorry", explanation: "pretend" } ] }
expect rean.audit(sos_sorry_thm).sound to be no
set sos_admit_thm to { kind: "theorem", name: "sum_of_squares_formula", params: sos_thm.params, statement: sos_thm.statement, proof_steps: [ { kind: "tactic_step", tactic: "admit", explanation: "pretend" } ] }
expect rean.audit(sos_admit_thm).sound to be no

set sos_unsafe_domain to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "i" } })
expect sos_unsafe_domain.valid to be no
expect contains(sos_unsafe_domain.error, "domain") to be yes
set sos_newline_domain to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "n\nINJECTED" }, body: { kind: "var", name: "i" } })
expect sos_newline_domain.valid to be no
set sos_long_binder to ""
set sos_binder_i to 0
while sos_binder_i < 5000
    set sos_long_binder to sos_long_binder + "i"
    set sos_binder_i to sos_binder_i + 1
end
set sos_oversized_binder to rean.validate_ast({ kind: "sum_range", binder: sos_long_binder, domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "i" } })
expect sos_oversized_binder.valid to be no
expect contains(sos_oversized_binder.error, "maximum length") to be yes

set sos_unsafe_thm to { kind: "theorem", name: "bad_sos", params: [], statement: { kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "i" } }, proof_steps: [] }
set sos_unsafe_text to rean.translate_theorem(sos_unsafe_thm)
expect contains(sos_unsafe_text, "invalid statement") to be yes
expect contains(sos_unsafe_text, "../../etc/passwd") to be no
set sos_injected_thm to { kind: "theorem", name: "evil\nQ.E.D.", params: [], statement: rean.make_var("n"), proof_steps: [] }
expect contains(rean.translate_theorem(sos_injected_thm), "\n") to be no
set sos_html_thm to { kind: "theorem", name: "sum_of_squares_formula", params: [], statement: { kind: "var", name: "<img src=x onerror=alert(1)>" }, proof_steps: [] }
set sos_html_text to rean.translate_theorem(sos_html_thm)
expect contains(sos_html_text, "<img") to be no
expect contains(sos_html_text, "&lt;img") to be yes
expect contains(sos_html_text, "&gt;") to be yes

expect rean.verify_roundtrip_ast(nothing).ok to be no
expect rean.verify_roundtrip_ast({ kind: "equals", left: { kind: "var", name: "x" } }).ok to be no
expect rean.deserialize_ast(nothing).ok to be no
expect rean.deserialize_ast("[]").ok to be no
expect rean.deserialize_ast("null").ok to be no

// 13d-ter. Gauss Sum Formula for Triangular Numbers Translation, Proof & AST Roundtrip
say "[13d-ter/16] Testing Gauss's triangular-number formula..."
set tri_thm to tri.get_theorem()
set tri_trans to rean.translate_theorem(tri_thm)
say "  Translation: " + tri_trans
say rean.explain_proof(tri_thm)
set tri_roundtrip to tri.verify_roundtrip()
say "  AST roundtrip: " + tri_roundtrip.reason

set tri_div_thm to tri.get_division_theorem()
set tri_div_trans to rean.translate_theorem(tri_div_thm)
say "  Division translation: " + tri_div_trans
say rean.explain_proof(tri_div_thm)

set tri_sum to tri.get_triangular_sum_definition()
expect tri_sum.kind to be "sum_range"
expect tri_sum.binder to be "i"
expect tri_sum.domain.name to be "range n"
expect tri_sum.body.kind to be "var"
expect tri_sum.body.name to be "i + 1"

set tri_successor to tri.get_successor_identity()
expect tri_successor.kind to be "equals"
expect tri_successor.left.name to be "n * (n + 1) + 2 * (n + 1)"
expect tri_successor.right.name to be "(n + 1) * ((n + 1) + 1)"

set tri_lemmas to tri.get_lemmas()
expect is_list(tri_lemmas) to be yes
expect length(tri_lemmas) to be 2
expect contains(tri_lemmas[0].tactic, "triSum_succ") to be yes
expect contains(tri_lemmas[0].explanation, "Nat.sum_range_succ") to be yes
expect contains(tri_lemmas[1].tactic, "triangular_succ_identity") to be yes

expect tri_roundtrip.ok to be yes
expect tri.verify_division_roundtrip().ok to be yes

// 13d-ter-bis. Triangular-number adversarial/negative hardening
set tri_adv_nil to tri._roundtrip(nothing)
expect tri_adv_nil.ok to be no
expect contains(tri_adv_nil.reason, "empty") to be yes
expect tri._roundtrip(5).ok to be no
expect tri._roundtrip("range n").ok to be no
set tri_adv_missing_body to tri._roundtrip({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" } })
expect tri_adv_missing_body.ok to be no
expect contains(tri_adv_missing_body.reason, "validation") to be yes
set tri_adv_unsafe_roundtrip to tri._roundtrip({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "i" } })
expect tri_adv_unsafe_roundtrip.ok to be no
expect contains(tri_adv_unsafe_roundtrip.reason, "domain") to be yes
expect tri._roundtrip({ kind: "bogus" }).ok to be no

set tri_adv_long_name to ""
set tri_adv_i to 0
while tri_adv_i < 5000
    set tri_adv_long_name to tri_adv_long_name + "x"
    set tri_adv_i to tri_adv_i + 1
end
set tri_adv_oversized to tri._roundtrip({ kind: "var", name: tri_adv_long_name })
expect tri_adv_oversized.ok to be no
expect contains(tri_adv_oversized.reason, "maximum length") to be yes

set tri_adv_escapes to ["sorry", "admit", "sorryAx", "native_decide", "ofReduceBool", "implemented_by", "axiom", "constant", "opaque", "unsafe", "extern"]
set tri_adv_e to 0
while tri_adv_e < length(tri_adv_escapes)
    set tri_adv_escape_thm to { kind: "theorem", name: "triangular_number", params: tri_thm.params, statement: tri_thm.statement, proof_steps: [ { kind: "tactic_step", tactic: tri_adv_escapes[tri_adv_e], explanation: "pretend" } ] }
    set tri_adv_escape_report to rean.audit(tri_adv_escape_thm)
    expect tri_adv_escape_report.sound to be no
    expect contains(tri_adv_escape_report.reason, "forbidden trust escape") to be yes
    set tri_adv_e to tri_adv_e + 1
end

set tri_adv_unicode_sorry to { kind: "theorem", name: "triangular_number", params: tri_thm.params, statement: tri_thm.statement, proof_steps: [ { kind: "tactic_step", tactic: "sorr\u200By", explanation: "pretend" } ] }
expect rean.audit(tri_adv_unicode_sorry).sound to be no

set tri_adv_drift_stmt to { kind: "forall", param: "n", type: "Bool", body: { kind: "equals", left: { kind: "var", name: "n" }, right: { kind: "var", name: "n" } } }
set tri_adv_drift_thm to { kind: "theorem", name: "triangular_number", params: ["n : Nat"], statement: tri_adv_drift_stmt, proof_steps: [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix n." } ] }
set tri_adv_drift_report to rean.audit(tri_adv_drift_thm)
expect tri_adv_drift_report.sound to be no
expect contains(tri_adv_drift_report.reason, "type") to be yes

set tri_adv_arrow_stmt to { kind: "forall", param: "f", type: "Function Nat Bool", body: { kind: "var", name: "f" } }
set tri_adv_arrow_thm to { kind: "theorem", name: "triangular_arrow_equiv", params: ["f : Nat -> Bool"], statement: tri_adv_arrow_stmt, proof_steps: [ { kind: "tactic_step", tactic: "intro f", explanation: "Fix f." } ] }
expect rean.audit(tri_adv_arrow_thm).sound to be yes

set tri_adv_safe_divisor to rean.validate_ast({ kind: "divisor_sum", binder: "d", domain: { kind: "app", fn: { kind: "const", name: "Nat.divisors" }, arg: { kind: "var", name: "n" } }, body: { kind: "var", name: "d" } })
expect tri_adv_safe_divisor.valid to be yes
set tri_adv_unsafe_divisor to rean.validate_ast({ kind: "divisor_sum", binder: "d", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "d" } })
expect tri_adv_unsafe_divisor.valid to be no
expect contains(tri_adv_unsafe_divisor.error, "domain") to be yes
set tri_adv_unsafe_fn to rean.validate_ast({ kind: "divisor_sum", binder: "d", domain: { kind: "app", fn: { kind: "const", name: "../../etc/passwd" }, arg: { kind: "var", name: "d" } }, body: { kind: "var", name: "d" } })
expect tri_adv_unsafe_fn.valid to be no
set tri_adv_unsafe_arg to rean.validate_ast({ kind: "divisor_sum", binder: "d", domain: { kind: "app", fn: { kind: "const", name: "Nat.divisors" }, arg: { kind: "var", name: "../escape" } }, body: { kind: "var", name: "d" } })
expect tri_adv_unsafe_arg.valid to be no
expect rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: ".hidden" }, body: { kind: "var", name: "i" } }).valid to be no
expect rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "\"hidden\"" }, body: { kind: "var", name: "i" } }).valid to be no
expect rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "n." }, body: { kind: "var", name: "i" } }).valid to be no
expect rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "n" }, body: { kind: "var", name: "i" } }).valid to be yes

set tri_adv_huge_thm to { kind: "theorem", name: tri_adv_long_name, params: tri_thm.params, statement: tri_thm.statement, proof_steps: tri_thm.proof_steps }
set tri_adv_huge_trans to rean.translate_theorem(tri_adv_huge_thm)
expect contains(tri_adv_huge_trans, "<oversized theorem name>") to be yes
expect length(tri_adv_huge_trans) < 2000 to be yes
expect contains(rean.explain_proof(tri_adv_huge_thm), "<oversized theorem name>") to be yes

set tri_adv_html_thm to { kind: "theorem", name: "triangular_number", params: tri_thm.params, statement: tri_thm.statement, proof_steps: [ { kind: "tactic_step", tactic: "exact <script>alert(1)</script>", explanation: "<img src=x onerror=alert(1)>" }, { kind: "tactic_step", tactic: "have h : 0 < n", explanation: "Keep the comparison readable." } ] }
set tri_adv_html_walk to rean.explain_proof(tri_adv_html_thm)
expect contains(tri_adv_html_walk, "<script") to be no
expect contains(tri_adv_html_walk, "<img") to be no
expect contains(tri_adv_html_walk, "0 < n") to be yes

// 13e. Primitive Pythagorean Triples Translation, Proof & AST Roundtrip
say "[13e/16] Testing primitive Pythagorean triples..."
set pyth_triples_thm to pyth_triples.get_theorem()
set pyth_triples_trans to rean.translate_theorem(pyth_triples_thm)
say "  Translation: " + pyth_triples_trans
say rean.explain_proof(pyth_triples_thm)
set pyth_triples_roundtrip to pyth_triples.verify_roundtrip()
say "  AST roundtrip: " + pyth_triples_roundtrip.reason

expect pyth_triples_trans to be "Theorem 'pythagorean_triples': for every natural number a, for every natural number b, for every natural number c, if a is greater than 0, then if b is greater than 0, then if c is greater than 0, then if a and b are coprime, then both if a ^ 2 + b ^ 2 is equal to c ^ 2, then there exists some natural number m such that there exists some natural number n such that both both both both either both a is equal to m ^ 2 - n ^ 2 and b is equal to 2 * m * n or both a is equal to 2 * m * n and b is equal to m ^ 2 - n ^ 2 and n < m and m and n are coprime and m - n is an odd integer and c is equal to m ^ 2 + n ^ 2 and if there exists some natural number m such that there exists some natural number n such that both both both both either both a is equal to m ^ 2 - n ^ 2 and b is equal to 2 * m * n or both a is equal to 2 * m * n and b is equal to m ^ 2 - n ^ 2 and n < m and m and n are coprime and m - n is an odd integer and c is equal to m ^ 2 + n ^ 2, then a ^ 2 + b ^ 2 is equal to c ^ 2 holds"

expect pyth_triples_thm.name to be "pythagorean_triples"
expect pyth_triples_thm.params[0] to be "a : Nat"
expect pyth_triples_thm.params[1] to be "b : Nat"
expect pyth_triples_thm.params[2] to be "c : Nat"
expect pyth_triples_thm.params[3] to be "ha : 0 < a"
expect pyth_triples_thm.params[4] to be "hb : 0 < b"
expect pyth_triples_thm.params[5] to be "hc : 0 < c"
expect pyth_triples_thm.params[6] to be "hcop : Nat.Coprime a b"

set pyth_triples_imports to pyth_triples.get_imports()
expect is_list(pyth_triples_imports) to be yes
expect length(pyth_triples_imports) to be 7
expect contains(pyth_triples_imports[0], "Init.Data.Nat.Gcd") to be yes
expect contains(pyth_triples_imports[1], "Init.Data.Nat.Coprime") to be yes
expect contains(pyth_triples_imports[2], "Init.Grind") to be yes
expect pyth_triples_imports[3] to be "PythagoreanTriples.Even"
expect pyth_triples_imports[4] to be "PythagoreanTriples.Odd"
expect pyth_triples_imports[5] to be "Nat.mul_self_inj"
expect pyth_triples_imports[6] to be "Nat.Coprime.eq_one_of_dvd"

set pyth_triples_lemmas to pyth_triples.get_lemmas()
expect is_list(pyth_triples_lemmas) to be yes
expect length(pyth_triples_lemmas) to be 4
expect contains(pyth_triples_lemmas[0].tactic, "even_or_odd") to be yes
expect contains(pyth_triples_lemmas[1].tactic, "Nat.mul_self_inj") to be yes
expect contains(pyth_triples_lemmas[2].tactic, "Nat.Coprime.eq_one_of_dvd") to be yes
expect contains(pyth_triples_lemmas[3].tactic, "Nat.sub_add_cancel") to be yes

// 13e-i. Pythagorean triples adversarial, malformed, unicode, and injection hardening
set pyth_nil_translation to rean.translate_theorem(nothing)
expect pyth_nil_translation to be "Theorem: unavailable"
set pyth_nil_walk to rean.explain_proof(nothing)
expect pyth_nil_walk to be "Proof Walkthrough: unavailable"

set pyth_missing_stmt to { kind: "theorem", name: "pythagorean_triples", params: pyth_triples_thm.params, statement: nothing, proof_steps: pyth_triples_thm.proof_steps }
expect rean.audit(pyth_missing_stmt).sound to be no
set pyth_empty_name to rean.validate_ast({ kind: "var", name: "" })
expect pyth_empty_name.valid to be no
expect contains(pyth_empty_name.error, "missing name") to be yes
set pyth_malformed to rean.validate_ast({ kind: "and", left: rean.make_var("a"), right: nothing })
expect pyth_malformed.valid to be no
expect contains(pyth_malformed.error, "missing left or right") to be yes
set pyth_oversized_name to rean.validate_ast({ kind: "var", name: sos_long_binder })
expect pyth_oversized_name.valid to be no
expect contains(pyth_oversized_name.error, "maximum length") to be yes
set pyth_unicode_text to rean.translate({ kind: "var", name: "x\u2028FAKE LOG" })
expect contains(pyth_unicode_text, "\u2028") to be no
expect contains(pyth_unicode_text, "FAKE LOG") to be yes

set nested_and to rean.make_and(rean.make_equals(rean.make_var("x"), rean.make_var("y")), rean.make_and(rean.make_equals(rean.make_var("p"), rean.make_var("q")), rean.make_equals(rean.make_var("u"), rean.make_var("v"))))
expect rean.translate(nested_and) to be "both x is equal to y and both p is equal to q and u is equal to v"
set nested_or to rean.make_or(rean.make_and(rean.make_var("a"), rean.make_var("b")), rean.make_and(rean.make_var("c"), rean.make_var("d")))
expect rean.translate(nested_or) to be "either both a and b or both c and d"
set nested_equals to rean.make_equals(rean.make_sub(rean.make_var("a"), rean.make_var("b")), rean.make_sub(rean.make_var("c"), rean.make_var("d")))
expect rean.translate(nested_equals) to be "a minus b is equal to c minus d"

set pyth_html_thm to { kind: "theorem", name: "pythagorean_triples", params: [], statement: { kind: "var", name: "<img src=x onerror=alert(1)>" }, proof_steps: [ { kind: "tactic_step", tactic: "<script>alert(1)</script>", explanation: "<b onmouseover=alert(2)>x</b>" } ] }
set pyth_html_translation to rean.translate_theorem(pyth_html_thm)
expect contains(pyth_html_translation, "<img") to be no
expect contains(pyth_html_translation, "&lt;img") to be yes
set pyth_html_walk to rean.explain_proof(pyth_html_thm)
expect contains(pyth_html_walk, "<script") to be no
expect contains(pyth_html_walk, "&lt;script") to be yes
expect contains(pyth_html_walk, "<b ") to be no
expect contains(pyth_html_walk, "&lt;b ") to be yes

set pyth_bad_kind_thm to { kind: "theorem", name: "pythagorean_triples", params: [], statement: { kind: "bad\nFAKE LOG" }, proof_steps: [ { kind: "tactic_step", tactic: "rfl", explanation: "reflexivity" } ] }
set pyth_bad_kind_audit to rean.audit(pyth_bad_kind_thm)
expect pyth_bad_kind_audit.sound to be no
expect contains(pyth_bad_kind_audit.reason, "\n") to be no
expect contains(pyth_bad_kind_audit.reason, "Unrecognized AST node kind") to be yes
set pyth_bad_kind_check to rean.validate_ast({ kind: "bad\nFAKE LOG" })
expect pyth_bad_kind_check.valid to be no
expect contains(pyth_bad_kind_check.error, "\n") to be no

// 14. Soundness Audit
say "[14/15] Auditing mathematical soundness..."
set audit_e to rean.audit(e_thm)
set audit_p to rean.audit(p_thm)
set audit_s to rean.audit(s_thm)
set audit_h to rean.audit(h_thm)
set audit_b to rean.audit(b_thm)
set audit_c to rean.audit(c_thm)
set audit_r to rean.audit(r_thm)
set audit_crt_thm to rean.audit(crt_thm_existence)
set audit_crt_thm_unique to rean.audit(crt_thm_uniqueness)
set audit_l to rean.audit(l_thm)
set audit_euler to rean.audit(euler_thm)
set audit_odd to rean.audit(odd_thm)
set audit_nicomachus to rean.audit(nicomachus_thm)
set audit_fib to rean.audit(fib_thm)
set audit_gcd_fib to rean.audit(gcd_fib_thm)
set audit_legendre to rean.audit(legendre_thm)
set audit_euclid_lemma to rean.audit(euclid_lemma_thm)
set audit_geometric to rean.audit(geometric_thm)
set audit_sos to rean.audit(sos_thm)
set audit_tri to rean.audit(tri_thm)
set audit_pyth_triples to rean.audit(pyth_triples_thm)
say "  Euclid audit: " + audit_e.reason
say "  Pythagoras audit: " + audit_p.reason
say "  sqrt(2) audit: " + audit_s.reason
say "  Pigeonhole audit: " + audit_h.reason
say "  Binomial audit: " + audit_b.reason
say "  Cauchy-Schwarz audit: " + audit_c.reason
say "  Chinese Remainder audit: " + audit_r.reason
say "  Constructive Chinese Remainder audit: " + audit_crt_thm.reason
say "  Chinese Remainder uniqueness audit: " + audit_crt_thm_unique.reason
say "  Lagrange audit: " + audit_l.reason
say "  Euler totient audit: " + audit_euler.reason
say "  Sum odd numbers audit: " + audit_odd.reason
say "  Nicomachus sum of cubes audit: " + audit_nicomachus.reason
say "  Fibonacci sum audit: " + audit_fib.reason
say "  GCD of Fibonacci numbers audit: " + audit_gcd_fib.reason
say "  Legendre formula audit: " + audit_legendre.reason
say "  Euclid lemma audit: " + audit_euclid_lemma.reason
say "  Geometric series audit: " + audit_geometric.reason
say "  Sum of squares audit: " + audit_sos.reason
say "  Triangular number audit: " + audit_tri.reason
say "  Pythagorean triples audit: " + audit_pyth_triples.reason

// 15. Hard assertions: the gate must fail on any regression
say "[15/15] Running hard assertions..."

set euler_audit to rean.audit(euler_thm)
expect euler_audit.sound to be yes
expect euler_audit.kernel_verified to be no
expect euler_audit.verification to be "structural"
expect contains(euler_audit.reason, "euler_totient") to be yes
expect contains(euler_audit.reason, "structural") to be yes
expect contains(euler_audit.reason, "kernel-verified") to be no

set euler_stmt to euler_thm.statement
expect euler_stmt.kind to be "forall"
expect euler_stmt.param to be "n"
expect euler_stmt.body.kind to be "implies"
expect euler_stmt.body.premise.kind to be "greater_than"
expect euler_stmt.body.premise.right.kind to be "const"
expect euler_stmt.body.premise.right.name to be "0"
expect euler_stmt.body.conclusion.left.kind to be "divisor_sum"
expect euler_stmt.body.conclusion.left.binder to be "d"
expect euler_stmt.body.conclusion.left.domain.kind to be "app"
expect euler_stmt.body.conclusion.left.domain.fn.name to be "Nat.divisors"
expect euler_stmt.body.conclusion.left.body.kind to be "app"
expect euler_stmt.body.conclusion.left.body.fn.name to be "Nat.totient"

set euler_walk to rean.explain_proof(euler_thm)
expect contains(euler_walk, "pairs_length") to be yes
expect contains(euler_walk, "pairs_length_eq") to be yes
expect contains(euler_walk, "pairOf") to be yes
expect contains(euler_walk, "indexOf") to be yes
expect contains(euler_walk, "Finset.sum_bij") to be no
expect contains(euler_walk, "Q.E.D.") to be yes

set odd_audit to rean.audit(odd_thm)
expect odd_audit.sound to be yes
expect odd_audit.kernel_verified to be no
expect odd_audit.verification to be "structural"
expect contains(odd_audit.reason, "sum_odd_numbers") to be yes

set odd_stmt to odd_thm.statement
expect odd_stmt.kind to be "forall"
expect odd_stmt.param to be "n"
expect odd_stmt.type to be "Nat"
expect odd_stmt.body.kind to be "equals"
expect odd_stmt.body.left.kind to be "sum_range"
expect odd_stmt.body.left.binder to be "i"
expect odd_stmt.body.left.domain.name to be "range n"
expect odd_stmt.body.left.body.name to be "2 * i + 1"
expect odd_stmt.body.right.kind to be "pow"
expect odd_stmt.body.right.base.name to be "n"
expect odd_stmt.body.right.exponent.name to be "2"

set odd_walk to rean.explain_proof(odd_thm)
expect contains(odd_walk, "induction n with") to be yes
expect contains(odd_walk, "sumOdd_succ") to be yes
expect contains(odd_walk, "Nat.pow_two") to be yes
expect contains(odd_walk, "square_succ") to be yes
expect contains(odd_walk, "ac_rfl") to be yes
expect contains(odd_walk, "Q.E.D.") to be yes

set odd_lean_src to files_read("lean/sum_odd_numbers.lean")
expect contains(odd_lean_src, "theorem sum_odd_numbers") to be yes
expect contains(odd_lean_src, "theorem sum_odd_numbers_list") to be yes
expect contains(odd_lean_src, "theorem sum_odd_numbers_forall") to be yes
expect contains(odd_lean_src, "#print axioms sum_odd_numbers") to be yes
expect contains(odd_lean_src, "sumOdd 5 = 25") to be yes
expect contains(odd_lean_src, "sumOdd 10 = 100") to be yes
expect contains(odd_lean_src, "sumOdd 5 ≠ 24") to be yes
expect contains(odd_lean_src, "sorry") to be no
expect contains(odd_lean_src, "admit") to be no

set nicomachus_audit to rean.audit(nicomachus_thm)
expect nicomachus_audit.sound to be yes
expect nicomachus_audit.kernel_verified to be no
expect nicomachus_audit.verification to be "structural"
expect contains(nicomachus_audit.reason, "nicomachus_sum_cubes") to be yes

set nicomachus_stmt to nicomachus_thm.statement
expect nicomachus_stmt.kind to be "forall"
expect nicomachus_stmt.param to be "n"
expect nicomachus_stmt.type to be "Nat"
expect nicomachus_stmt.body.kind to be "equals"
expect nicomachus_stmt.body.left.kind to be "sum_range"
expect nicomachus_stmt.body.left.binder to be "i"
expect nicomachus_stmt.body.left.domain.name to be "range n"
expect nicomachus_stmt.body.left.body.kind to be "pow"
expect nicomachus_stmt.body.left.body.base.name to be "i"
expect nicomachus_stmt.body.left.body.exponent.name to be "3"
expect nicomachus_stmt.body.right.kind to be "pow"
expect nicomachus_stmt.body.right.base.kind to be "sum_range"
expect nicomachus_stmt.body.right.base.binder to be "i"
expect nicomachus_stmt.body.right.base.domain.name to be "range n"
expect nicomachus_stmt.body.right.base.body.name to be "i"
expect nicomachus_stmt.body.right.exponent.name to be "2"
expect rean.validate_ast(nicomachus_stmt).valid to be yes

set nicomachus_walk to rean.explain_proof(nicomachus_thm)
expect contains(nicomachus_walk, "induction n with") to be yes
expect contains(nicomachus_walk, "cubeSum_succ") to be yes
expect contains(nicomachus_walk, "triSum_succ") to be yes
expect contains(nicomachus_walk, "double_triSum") to be yes
expect contains(nicomachus_walk, "nicomachus_step") to be yes
expect contains(nicomachus_walk, "grind") to be yes
expect contains(nicomachus_walk, "Q.E.D.") to be yes

set nicomachus_lean_src to files_read("lean/nicomachus_sum_cubes.lean")
expect contains(nicomachus_lean_src, "def triSum") to be yes
expect contains(nicomachus_lean_src, "def cubeSum") to be yes
expect contains(nicomachus_lean_src, "theorem triSum_succ") to be yes
expect contains(nicomachus_lean_src, "theorem cubeSum_succ") to be yes
expect contains(nicomachus_lean_src, "theorem double_triSum_succ") to be yes
expect contains(nicomachus_lean_src, "theorem double_triSum") to be yes
expect contains(nicomachus_lean_src, "theorem nicomachus_step") to be yes
expect contains(nicomachus_lean_src, "theorem nicomachus_sum_cubes") to be yes
expect contains(nicomachus_lean_src, "theorem nicomachus_sum_cubes_list") to be yes
expect contains(nicomachus_lean_src, "theorem nicomachus_sum_cubes_forall") to be yes
expect contains(nicomachus_lean_src, "theorem nicomachus_sum_cubes_shifted") to be yes
expect contains(nicomachus_lean_src, "#print axioms nicomachus_sum_cubes") to be yes
expect contains(nicomachus_lean_src, "cubeSum 5 = 100") to be yes
expect contains(nicomachus_lean_src, "cubeSum 10 = 2025") to be yes
expect contains(nicomachus_lean_src, "cubeSum 5 ≠ 99") to be yes
expect contains(nicomachus_lean_src, "cubeSum 10 ≠ 2024") to be yes
expect contains(nicomachus_lean_src, "Lean.collectAxioms") to be yes
expect contains(nicomachus_lean_src, "unexpected axioms") to be yes
expect contains(nicomachus_lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
expect contains(nicomachus_lean_src, "sorry") to be no
expect contains(nicomachus_lean_src, "admit") to be no
expect contains(nicomachus_lean_src, "sorryAx") to be no
expect contains(nicomachus_lean_src, "native_decide") to be no
expect contains(nicomachus_lean_src, "implemented_by") to be no
expect contains(nicomachus_lean_src, "ofReduceBool") to be no
expect contains(nicomachus_lean_src, "axiom ") to be no
expect contains(nicomachus_lean_src, "constant ") to be no
expect contains(nicomachus_lean_src, "opaque ") to be no
expect contains(nicomachus_lean_src, "unsafe ") to be no
expect contains(nicomachus_lean_src, "extern ") to be no

set nicomachus_atomic_square to rean.translate({ kind: "pow", base: { kind: "var", name: "n" }, exponent: { kind: "const", name: "2" } })
expect nicomachus_atomic_square to be "n squared"
set nicomachus_sum_base to { kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "i" } }
set nicomachus_sum_cube to rean.translate({ kind: "pow", base: nicomachus_sum_base, exponent: { kind: "const", name: "3" } })
expect nicomachus_sum_cube to be "the cube of (the sum over i in range n of i)"
set nicomachus_product_base to { kind: "mul", left: { kind: "var", name: "a" }, right: { kind: "var", name: "b" } }
set nicomachus_product_square to rean.translate({ kind: "pow", base: nicomachus_product_base, exponent: { kind: "const", name: "2" } })
expect nicomachus_product_square to be "the square of (a multiplied by b)"
set nicomachus_variable_exponent to rean.translate({ kind: "pow", base: nicomachus_sum_base, exponent: { kind: "var", name: "k" } })
expect nicomachus_variable_exponent to be "the value (the sum over i in range n of i) raised to the power k"

set nicomachus_bad_domain to { kind: "theorem", name: "bad_nicomachus", statement: { kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "i" } }, proof_steps: [] }
set nicomachus_bad_domain_text to rean.translate_theorem(nicomachus_bad_domain)
expect contains(nicomachus_bad_domain_text, "invalid statement") to be yes
expect contains(nicomachus_bad_domain_text, "../../etc/passwd") to be no

set nicomachus_bad_var_domain to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "../escape" }, body: { kind: "var", name: "i" } })
expect nicomachus_bad_var_domain.valid to be no
set nicomachus_safe_range_domain to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "i" } })
expect nicomachus_safe_range_domain.valid to be yes

set nicomachus_nested_bad_pow to rean.validate_ast({ kind: "pow", base: { kind: "pow", base: { kind: "var", name: "i" } }, exponent: { kind: "const", name: "2" } })
expect nicomachus_nested_bad_pow.valid to be no
expect contains(nicomachus_nested_bad_pow.error, "pow") to be yes
set nicomachus_missing_pow_base to rean.validate_ast({ kind: "pow", exponent: { kind: "const", name: "2" } })
expect nicomachus_missing_pow_base.valid to be no
expect contains(nicomachus_missing_pow_base.error, "pow") to be yes

expect files_read("modules/NicomachusSumCubes.rb") to be files_read("theorems/nicomachus_sum_cubes.rb")

set fib_audit to rean.audit(fib_thm)
expect fib_audit.sound to be yes
expect fib_audit.kernel_verified to be no
expect fib_audit.verification to be "structural"
expect contains(fib_audit.reason, "fibonacci_sum") to be yes

set fib_stmt to fib_thm.statement
expect fib_stmt.kind to be "forall"
expect fib_stmt.param to be "n"
expect fib_stmt.type to be "Nat"
expect fib_stmt.body.kind to be "equals"
expect fib_stmt.body.left.kind to be "sum_range"
expect fib_stmt.body.left.binder to be "i"
expect fib_stmt.body.left.domain.name to be "range n"
expect fib_stmt.body.left.body.name to be "fib i"
expect fib_stmt.body.right.kind to be "var"
expect fib_stmt.body.right.name to be "fib (n + 1) - 1"

set fib_def to fib.get_fib_definition()
expect fib_def.sequence to be "fib"
expect length(fib_def.equations) to be 3
expect fib_def.equations[0].left.arg.name to be "0"
expect fib_def.equations[0].right.name to be "0"
expect fib_def.equations[1].left.arg.name to be "1"
expect fib_def.equations[1].right.name to be "1"
expect fib_def.equations[2].left.arg.name to be "n + 2"
expect fib_def.equations[2].right.name to be "fib (n + 1) + fib n"

set fib_walk to rean.explain_proof(fib_thm)
expect contains(fib_walk, "induction n with") to be yes
expect contains(fib_walk, "fibSum_succ") to be yes
expect contains(fib_walk, "fibSum_add_one") to be yes
expect contains(fib_walk, "fib_add_two") to be yes
expect contains(fib_walk, "fib_add_two_ge_one") to be yes
expect contains(fib_walk, "fib_pos") to be yes
expect contains(fib_walk, "omega") to be yes
expect contains(fib_walk, "Q.E.D.") to be yes

set fib_lean_src to files_read("lean/fibonacci_sum.lean")
expect contains(fib_lean_src, "def fib : Nat") to be yes
expect contains(fib_lean_src, "def fibSum") to be yes
expect contains(fib_lean_src, "theorem fib_add_two") to be yes
expect contains(fib_lean_src, "theorem fibSum_succ") to be yes
expect contains(fib_lean_src, "theorem fib_add_two_ge_one") to be yes
expect contains(fib_lean_src, "theorem fibSum_add_one") to be yes
expect contains(fib_lean_src, "theorem fibonacci_sum") to be yes
expect contains(fib_lean_src, "theorem fibonacci_sum_list") to be yes
expect contains(fib_lean_src, "theorem fibonacci_sum_forall") to be yes
expect contains(fib_lean_src, "#print axioms fibonacci_sum") to be yes
expect contains(fib_lean_src, "fibSum 5 = 7") to be yes
expect contains(fib_lean_src, "fibSum 10 = 88") to be yes
expect contains(fib_lean_src, "fibSum 5 ≠ 6") to be yes
expect contains(fib_lean_src, "sorry") to be no
expect contains(fib_lean_src, "admit") to be no

set gcd_fib_audit to rean.audit(gcd_fib_thm)
expect gcd_fib_audit.sound to be yes
expect gcd_fib_audit.kernel_verified to be no
expect gcd_fib_audit.verification to be "structural"
expect contains(gcd_fib_audit.reason, "gcd_fibonacci") to be yes

set gcd_fib_stmt to gcd_fib_thm.statement
expect gcd_fib_stmt.kind to be "forall"
expect gcd_fib_stmt.param to be "m"
expect gcd_fib_stmt.type to be "Nat"
expect gcd_fib_stmt.body.kind to be "forall"
expect gcd_fib_stmt.body.param to be "n"
expect gcd_fib_stmt.body.type to be "Nat"
expect gcd_fib_stmt.body.body.kind to be "equals"
expect gcd_fib_stmt.body.body.left.kind to be "predicate"
expect gcd_fib_stmt.body.body.left.name to be "Gcd"
expect gcd_fib_stmt.body.body.left.args[0].name to be "fib m"
expect gcd_fib_stmt.body.body.left.args[1].name to be "fib n"
expect gcd_fib_stmt.body.body.right.kind to be "app"
expect gcd_fib_stmt.body.body.right.fn.name to be "fib"
expect gcd_fib_stmt.body.body.right.arg.kind to be "predicate"
expect gcd_fib_stmt.body.body.right.arg.name to be "Gcd"
expect gcd_fib_stmt.body.body.right.arg.args[0].name to be "m"
expect gcd_fib_stmt.body.body.right.arg.args[1].name to be "n"

set gcd_fib_def to gcd_fib.get_fib_definition()
expect gcd_fib_def.sequence to be "fib"
expect length(gcd_fib_def.equations) to be 3
expect gcd_fib_def.equations[0].right.name to be "0"
expect gcd_fib_def.equations[1].right.name to be "1"
expect gcd_fib_def.equations[2].left.arg.name to be "n + 2"
expect gcd_fib_def.equations[2].right.name to be "fib (n + 1) + fib n"

set gcd_fib_lemmas to gcd_fib.get_lemmas()
expect length(gcd_fib_lemmas) to be 5
expect gcd_fib_lemmas[0].name to be "fib_add"
expect gcd_fib_lemmas[1].name to be "fib_coprime_succ"
expect gcd_fib_lemmas[2].name to be "fib_gcd_add"
expect gcd_fib_lemmas[3].name to be "fib_gcd_mod"
expect gcd_fib_lemmas[4].name to be "fib_dvd_of_dvd"

set gcd_fib_addition to gcd_fib.get_addition_lemma()
set gcd_fib_addition_premise to gcd_fib_addition.statement.body.body.premise
expect gcd_fib_addition_premise.kind to be "greater_than"
expect gcd_fib_addition_premise.left.name to be "b"
expect gcd_fib_addition_premise.right.name to be "0"
set gcd_fib_addition_text to rean.translate_theorem(gcd_fib_addition)
expect contains(gcd_fib_addition_text, "if b is greater than 0, then") to be yes
expect contains(gcd_fib_addition_text, "if 0 is greater than") to be no

set gcd_fib_shift to gcd_fib.get_gcd_add_lemma()
set gcd_fib_shift_premise to gcd_fib_shift.statement.body.body.premise
expect gcd_fib_shift_premise.kind to be "greater_than"
expect gcd_fib_shift_premise.left.name to be "m"
expect gcd_fib_shift_premise.right.name to be "0"
set gcd_fib_shift_text to rean.translate_theorem(gcd_fib_shift)
expect contains(gcd_fib_shift_text, "if m is greater than 0") to be yes
expect contains(gcd_fib_shift_text, "if 0 is greater than") to be no

set gcd_fib_step to gcd_fib.get_gcd_step_lemma()
set gcd_fib_step_premise to gcd_fib_step.statement.body.body.premise
expect gcd_fib_step_premise.kind to be "greater_than"
expect gcd_fib_step_premise.left.name to be "m"
expect gcd_fib_step_premise.right.name to be "0"
set gcd_fib_step_text to rean.translate_theorem(gcd_fib_step)
expect contains(gcd_fib_step_text, "if m is greater than 0") to be yes
expect contains(gcd_fib_step_text, "if 0 is greater than") to be no

set gcd_fib_invalid_rt to rean.verify_roundtrip_ast({ kind: "equals", left: { kind: "var", name: "x" } })
expect gcd_fib_invalid_rt.ok to be no
expect contains(gcd_fib_invalid_rt.reason, "failed validation") to be yes

set gcd_fib_divisibility_text to rean.translate_theorem(gcd_fib.get_divisibility_lemma())
expect contains(gcd_fib_divisibility_text, "m divides n") to be yes
expect contains(gcd_fib_divisibility_text, "fib m divides fib n") to be yes

set gcd_fib_arity_one to rean.validate_ast({ kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "m" }] })
expect gcd_fib_arity_one.valid to be no
expect contains(gcd_fib_arity_one.error, "exactly 2") to be yes
set gcd_fib_arity_three to rean.validate_ast({ kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }, { kind: "var", name: "c" }] })
expect gcd_fib_arity_three.valid to be no
set gcd_fib_nat_arity to rean.validate_ast({ kind: "predicate", name: "Nat.gcd", args: [{ kind: "var", name: "m" }] })
expect gcd_fib_nat_arity.valid to be no
set dvd_fib_arity_one to rean.validate_ast({ kind: "predicate", name: "Dvd", args: [{ kind: "var", name: "m" }] })
expect dvd_fib_arity_one.valid to be no
set dvd_fib_arity_three to rean.validate_ast({ kind: "predicate", name: "Dvd", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }, { kind: "var", name: "c" }] })
expect dvd_fib_arity_three.valid to be no
set nat_dvd_fib_arity to rean.validate_ast({ kind: "predicate", name: "Nat.dvd", args: [{ kind: "var", name: "m" }] })
expect nat_dvd_fib_arity.valid to be no
set gcd_fib_arity_two to rean.validate_ast({ kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "m" }, { kind: "var", name: "n" }] })
expect gcd_fib_arity_two.valid to be yes
set dvd_fib_arity_two to rean.validate_ast({ kind: "predicate", name: "Dvd", args: [{ kind: "var", name: "m" }, { kind: "var", name: "n" }] })
expect dvd_fib_arity_two.valid to be yes

set gcd_fib_bad_theorem to {
    kind: "theorem",
    name: "unary_gcd_conjecture",
    params: [],
    statement: { kind: "forall", param: "m", type: "Nat", body: { kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "m" }] } },
    proof_steps: [{ kind: "tactic_step", tactic: "intro m", explanation: "Fix m." }]
}
expect rean.audit(gcd_fib_bad_theorem).sound to be no

set gcd_fib_bad_text to rean.translate({ kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "m" }] })
expect contains(gcd_fib_bad_text, "invalid") to be yes
expect contains(gcd_fib_bad_text, "greatest common divisor") to be no
set gcd_fib_three_text to rean.translate({ kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "alpha" }, { kind: "var", name: "beta" }, { kind: "var", name: "gamma" }] })
expect contains(gcd_fib_three_text, "invalid") to be yes
expect contains(gcd_fib_three_text, "gamma") to be no
set dvd_fib_bad_text to rean.translate({ kind: "predicate", name: "Dvd", args: [{ kind: "var", name: "m" }] })
expect contains(dvd_fib_bad_text, "invalid") to be yes
expect contains(dvd_fib_bad_text, "divides") to be no

set gcd_fib_nested_text to rean.translate({
    kind: "predicate",
    name: "Gcd",
    args: [
        { kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }] },
        { kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "c" }, { kind: "var", name: "d" }] }
    ]
})
expect gcd_fib_nested_text to be "the greatest common divisor of the greatest common divisor of a and b and the greatest common divisor of c and d"
set gcd_fib_prime_text to rean.translate({ kind: "predicate", name: "Gcd", args: [{ kind: "predicate", name: "Prime", args: [{ kind: "var", name: "m" }] }, { kind: "var", name: "n" }] })
expect gcd_fib_prime_text to be "the greatest common divisor of m is a prime number and n"
expect contains(gcd_fib_prime_text, "is a prime number is a prime number") to be no

set gcd_fib_node_args to []
set gcd_fib_node_i to 0
while gcd_fib_node_i < 5000
    set gcd_fib_node_args to push(gcd_fib_node_args, { kind: "var", name: "x" })
    set gcd_fib_node_i to gcd_fib_node_i + 1
end
set gcd_fib_boundary_low to rean.validate_ast({ kind: "predicate", name: "Bulk", args: take(gcd_fib_node_args, 4999) })
expect gcd_fib_boundary_low.valid to be yes
set gcd_fib_boundary_high to rean.validate_ast({ kind: "predicate", name: "Bulk", args: gcd_fib_node_args })
expect gcd_fib_boundary_high.valid to be yes

set gcd_fib_text_args to []
set gcd_fib_text_i to 0
while gcd_fib_text_i < 10000
    set gcd_fib_text_args to push(gcd_fib_text_args, "x")
    set gcd_fib_text_i to gcd_fib_text_i + 1
end
set gcd_fib_over_limit to rean.validate_ast({ kind: "predicate", name: "Bulk", args: gcd_fib_text_args })
expect gcd_fib_over_limit.valid to be no
expect contains(gcd_fib_over_limit.error, "maximum node count") to be yes


set gcd_fib_walk to rean.explain_proof(gcd_fib_thm)
expect contains(gcd_fib_walk, "Nat.gcd.induction") to be yes
expect contains(gcd_fib_walk, "Nat.gcd_rec") to be yes
expect contains(gcd_fib_walk, "fib_gcd_mod") to be yes
expect contains(gcd_fib_walk, "fib_add") to be yes
expect contains(gcd_fib_walk, "Q.E.D.") to be yes

set gcd_fib_lean_src to files_read("lean/gcd_fibonacci.lean")
expect contains(gcd_fib_lean_src, "def fib : Nat") to be yes
expect contains(gcd_fib_lean_src, "theorem fib_add_succ") to be yes
expect contains(gcd_fib_lean_src, "theorem fib_add ") to be yes
expect contains(gcd_fib_lean_src, "theorem fib_coprime_succ") to be yes
expect contains(gcd_fib_lean_src, "theorem fib_gcd_add") to be yes
expect contains(gcd_fib_lean_src, "theorem fib_gcd_mul_add") to be yes
expect contains(gcd_fib_lean_src, "theorem fib_gcd_mod") to be yes
expect contains(gcd_fib_lean_src, "theorem fib_dvd_of_dvd") to be yes
expect contains(gcd_fib_lean_src, "theorem gcd_fibonacci ") to be yes
expect contains(gcd_fib_lean_src, "theorem gcd_fibonacci_forall") to be yes
expect contains(gcd_fib_lean_src, "Nat.gcd (fib m) (fib n) = fib (Nat.gcd m n)") to be yes
expect contains(gcd_fib_lean_src, "Nat.gcd_rec") to be yes
expect contains(gcd_fib_lean_src, "Nat.gcd.induction") to be yes
expect contains(gcd_fib_lean_src, "#print axioms gcd_fibonacci") to be yes
expect contains(gcd_fib_lean_src, "Lean.collectAxioms") to be yes
expect contains(gcd_fib_lean_src, "unexpected axioms") to be yes
expect contains(gcd_fib_lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
expect contains(gcd_fib_lean_src, "Nat.gcd (fib 0) (fib 0) = fib (Nat.gcd 0 0)") to be yes
expect contains(gcd_fib_lean_src, "Nat.gcd (fib 0) (fib 5) = fib (Nat.gcd 0 5)") to be yes
expect contains(gcd_fib_lean_src, "Nat.gcd (fib 5) (fib 0) = fib (Nat.gcd 5 0)") to be yes
expect contains(gcd_fib_lean_src, "Nat.gcd (fib 12) (fib 18) = fib (Nat.gcd 12 18)") to be yes
expect contains(gcd_fib_lean_src, "Nat.gcd (fib 10) (fib 15) ≠ fib 1") to be yes
expect contains(gcd_fib_lean_src, "fib 10 ∣ fib 20") to be yes
expect contains(gcd_fib_lean_src, "¬ fib 4 ∣ fib 10") to be yes
expect contains(gcd_fib_lean_src, "sorry") to be no
expect contains(gcd_fib_lean_src, "admit") to be no
expect contains(gcd_fib_lean_src, "sorryAx") to be no

set legendre_audit to rean.audit(legendre_thm)
expect legendre_audit.sound to be yes
expect legendre_audit.kernel_verified to be no
expect legendre_audit.verification to be "structural"
expect contains(legendre_audit.reason, "legendre_formula") to be yes

set legendre_stmt to legendre_thm.statement
expect legendre_stmt.kind to be "forall"
expect legendre_stmt.param to be "p"
expect legendre_stmt.type to be "Nat"
expect legendre_stmt.body.kind to be "forall"
expect legendre_stmt.body.param to be "n"
expect legendre_stmt.body.type to be "Nat"
expect legendre_stmt.body.body.kind to be "implies"
expect legendre_stmt.body.body.premise.kind to be "predicate"
expect legendre_stmt.body.body.premise.name to be "Prime"
expect legendre_stmt.body.body.premise.args[0].name to be "p"
expect legendre_stmt.body.body.conclusion.kind to be "equals"
expect legendre_stmt.body.body.conclusion.left.kind to be "factorial_val"
expect legendre_stmt.body.body.conclusion.left.base.name to be "p"
expect legendre_stmt.body.body.conclusion.left.operand.kind to be "var"
expect legendre_stmt.body.body.conclusion.left.operand.name to be "n"
expect legendre_stmt.body.body.conclusion.right.kind to be "finset_sum"
expect legendre_stmt.body.body.conclusion.right.binder to be "k"
expect legendre_stmt.body.body.conclusion.right.domain.name to be "range n"
expect legendre_stmt.body.body.conclusion.right.body.kind to be "floor_div"
expect legendre_stmt.body.body.conclusion.right.body.numerator.name to be "n"
expect legendre_stmt.body.body.conclusion.right.body.denominator.kind to be "pow"
expect legendre_stmt.body.body.conclusion.right.body.denominator.base.name to be "p"
expect legendre_stmt.body.body.conclusion.right.body.denominator.exponent.name to be "k + 1"

expect contains(legendre_trans, "legendre_formula") to be yes
expect contains(legendre_trans, "for every natural number p") to be yes
expect contains(legendre_trans, "for every natural number n") to be yes
expect contains(legendre_trans, "p is a prime number") to be yes
expect contains(legendre_trans, "p-adic valuation") to be yes
expect contains(legendre_trans, "factorial of n") to be yes
expect contains(legendre_trans, "sum over k in range n") to be yes
expect contains(legendre_trans, "floor of n divided by") to be yes
expect contains(legendre_trans, "raised to the power k + 1") to be yes

set legendre_walk to rean.explain_proof(legendre_thm)
expect contains(legendre_walk, "induction n with") to be yes
expect contains(legendre_walk, "List.range_succ") to be yes
expect contains(legendre_walk, "Nat.lt_pow_self") to be yes
expect contains(legendre_walk, "Nat.succ_div") to be yes
expect contains(legendre_walk, "sum_map_add") to be yes
expect contains(legendre_walk, "legendreSum_succ") to be yes
expect contains(legendre_walk, "omega") to be yes
expect contains(legendre_walk, "Q.E.D.") to be yes

set legendre_lean_src to files_read("lean/legendre_formula.lean")
expect contains(legendre_lean_src, "def Prime") to be yes
expect contains(legendre_lean_src, "def factorial : Nat") to be yes
expect contains(legendre_lean_src, "def padicVal") to be yes
expect contains(legendre_lean_src, "def factorialVal") to be yes
expect contains(legendre_lean_src, "def legendreSum") to be yes
expect contains(legendre_lean_src, "theorem sum_map_add") to be yes
expect contains(legendre_lean_src, "theorem legendreSum_succ") to be yes
expect contains(legendre_lean_src, "theorem legendre_formula") to be yes
expect contains(legendre_lean_src, "theorem legendre_formula_prime") to be yes
expect contains(legendre_lean_src, "theorem factorialVal_succ") to be yes
expect contains(legendre_lean_src, "theorem factorialVal_zero") to be yes
expect contains(legendre_lean_src, "theorem legendreSum_zero") to be yes
expect contains(legendre_lean_src, "#print axioms legendre_formula") to be yes
expect contains(legendre_lean_src, "factorialVal p n = legendreSum p n") to be yes
expect contains(legendre_lean_src, "factorialVal 2 0 = 0") to be yes
expect contains(legendre_lean_src, "legendreSum 2 0 = 0") to be yes
expect contains(legendre_lean_src, "factorialVal 2 1 = 0") to be yes
expect contains(legendre_lean_src, "legendreSum 2 1 = 0") to be yes
expect contains(legendre_lean_src, "padicVal 2 12 = 2") to be yes
expect contains(legendre_lean_src, "factorialVal 2 6 = 4") to be yes
expect contains(legendre_lean_src, "legendreSum 2 6 = 4") to be yes
expect contains(legendre_lean_src, "factorialVal 2 10 = 8") to be yes
expect contains(legendre_lean_src, "legendreSum 2 10 = 8") to be yes
expect contains(legendre_lean_src, "factorialVal 3 10 = 4") to be yes
expect contains(legendre_lean_src, "legendreSum 3 10 = 4") to be yes
expect contains(legendre_lean_src, "factorialVal 5 20 = 4") to be yes
expect contains(legendre_lean_src, "legendreSum 5 20 = 4") to be yes
expect contains(legendre_lean_src, "factorialVal 2 10 ≠ 7") to be yes
expect contains(legendre_lean_src, "legendreSum 2 10 ≠ 9") to be yes
expect contains(legendre_lean_src, "factorialVal 2 6 ≠ 3") to be yes
expect contains(legendre_lean_src, "legendreSum 2 6 ≠ 5") to be yes
expect contains(legendre_lean_src, "Lean.collectAxioms") to be yes
expect contains(legendre_lean_src, "unexpected axioms") to be yes
expect contains(legendre_lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
expect contains(legendre_lean_src, "factorial 0 = 1") to be yes
expect contains(legendre_lean_src, "padicVal 2 2 = 1") to be yes
expect contains(legendre_lean_src, "factorialVal 2 2 = 1") to be yes
expect contains(legendre_lean_src, "legendreSum 2 2 = 1") to be yes
expect contains(legendre_lean_src, "factorialVal 2 4 = 3") to be yes
expect contains(legendre_lean_src, "legendreSum 2 4 = 3") to be yes
expect contains(legendre_lean_src, "factorialVal 2 8 = 7") to be yes
expect contains(legendre_lean_src, "legendreSum 2 8 = 7") to be yes
expect contains(legendre_lean_src, "factorialVal 2 10 ≠ 6") to be yes
expect contains(legendre_lean_src, "legendreSum 2 10 ≠ 6") to be yes
expect contains(legendre_lean_src, "padicVal p (Nat.factorial n)") to be no
expect contains(legendre_lean_src, "sorry") to be no
expect contains(legendre_lean_src, "admit") to be no
expect contains(legendre_lean_src, "sorryAx") to be no
expect contains(legendre_lean_src, "axiom ") to be no
expect contains(legendre_lean_src, "constant ") to be no

// Edge-case hardening: faithful factorial_val validation, translation and
// injection resistance.
set legendre_valuation to legendre_stmt.body.body.conclusion.left
expect rean.validate_ast(legendre_valuation).valid to be yes
set missing_fval_base to rean.validate_ast({ kind: "factorial_val", operand: { kind: "var", name: "n" } })
expect missing_fval_base.valid to be no
expect contains(missing_fval_base.error, "factorial_val") to be yes
set missing_fval_operand to rean.validate_ast({ kind: "factorial_val", base: { kind: "var", name: "p" } })
expect missing_fval_operand.valid to be no
expect contains(missing_fval_operand.error, "factorial_val") to be yes
set missing_padic_operand to rean.validate_ast({ kind: "padic_val", base: { kind: "var", name: "p" } })
expect missing_padic_operand.valid to be no
expect contains(missing_padic_operand.error, "padic_val") to be yes
set missing_sum_body to rean.validate_ast({ kind: "finset_sum", binder: "k", domain: { kind: "const", name: "range n" } })
expect missing_sum_body.valid to be no
expect contains(missing_sum_body.error, "finset_sum") to be yes
set missing_floor_den to rean.validate_ast({ kind: "floor_div", numerator: { kind: "var", name: "n" } })
expect missing_floor_den.valid to be no
expect contains(missing_floor_den.error, "floor_div") to be yes

set legendre_before_json to rean.serialize_ast(legendre_stmt)
set legendre_restored to rean.deserialize_ast(legendre_before_json)
expect rean.serialize_ast(legendre_restored) to be legendre_before_json
expect legendre_restored.kind to be "forall"
expect legendre_restored.body.body.conclusion.left.kind to be "factorial_val"
expect legendre_restored.body.body.conclusion.right.kind to be "finset_sum"

set injected_type to rean.type_to_english("Nat\nINJECTED")
expect injected_type to be "Nat INJECTED"
expect contains(injected_type, "\n") to be no
set tabbed_type to rean.type_to_english("\tNat")
expect contains(tabbed_type, "\t") to be no
set escaped_type to rean.type_to_english("Nat\u001b[31mRED")
expect contains(escaped_type, "\u001b") to be no
set line_sep_type to rean.type_to_english("Nat\u2028INJECTED")
expect contains(line_sep_type, "\u2028") to be no
set para_sep_type to rean.type_to_english("Nat\u2029INJECTED")
expect contains(para_sep_type, "\u2029") to be no
set zero_width_type to rean.type_to_english("Nat\u200bINJECTED")
expect contains(zero_width_type, "\u200b") to be no
set bidi_type to rean.type_to_english("Nat\u202eINJECTED")
expect contains(bidi_type, "\u202e") to be no
set c1_type to rean.type_to_english("Nat\u009fINJECTED")
expect contains(c1_type, "\u009f") to be no
set nbsp_type to rean.type_to_english("Nat\u00a0INJECTED")
expect contains(nbsp_type, "\u00a0") to be no
set bom_type to rean.type_to_english("Nat\ufeffINJECTED")
expect contains(bom_type, "\ufeff") to be no
set evil_name to "x\u2028FAKE LOG LINE"
set evil_var_text to rean.translate({ kind: "var", name: evil_name })
expect contains(evil_var_text, "\u2028") to be no
set evil_theorem_text to rean.translate_theorem({ kind: "theorem", name: evil_name, statement: rean.make_var("n"), proof_steps: [] })
expect contains(evil_theorem_text, "\u2028") to be no

set json_number to rean.deserialize_ast("42")
expect json_number.ok to be no
expect json_number.kind to be "error"
set json_list to rean.deserialize_ast("[]")
expect json_list.ok to be no
expect json_list.kind to be "error"
set json_null to rean.deserialize_ast("null")
expect json_null.ok to be no
expect json_null.kind to be "error"
set json_object to rean.deserialize_ast("{\"foo\":1}")
expect json_object.ok to be no
expect json_object.kind to be "error"
set json_bad_kind to rean.deserialize_ast("{\"kind\":\"bogus\"}")
expect json_bad_kind.ok to be no

set long_text to ""
set long_i to 0
while long_i < 5000
    set long_text to long_text + "a"
    set long_i to long_i + 1
end
set long_name to rean.validate_ast({ kind: "var", name: long_text })
expect long_name.valid to be no
expect contains(long_name.error, "maximum length") to be yes
set long_arg to rean.validate_ast({ kind: "predicate", name: "P", args: [long_text] })
expect long_arg.valid to be no
expect contains(long_arg.error, "maximum length") to be yes

set many_args to []
set arg_i to 0
while arg_i < 10001
    set many_args to push(many_args, "x")
    set arg_i to arg_i + 1
end
set too_many_args to rean.validate_ast({ kind: "predicate", name: "P", args: many_args })
expect too_many_args.valid to be no
expect contains(too_many_args.error, "maximum node count") to be yes

// Malformed statement translation must remain total and never throw.
set bad_args_text to rean.translate({ kind: "predicate", name: "P", args: 42 })
expect is_text(bad_args_text) to be yes
set bad_args_record_text to rean.translate({ kind: "predicate", name: "P", args: { kind: "var", name: "x" } })
expect is_text(bad_args_record_text) to be yes
set bad_body_text to rean.translate({ kind: "forall", param: "n", type: "Nat", body: 42 })
expect is_text(bad_body_text) to be yes
expect contains(bad_body_text, "unknown mathematical expression") to be yes
set bad_app_text to rean.translate({ kind: "app", fn: 42, arg: { kind: "var", name: "x" } })
expect is_text(bad_app_text) to be yes
set missing_exp_text to rean.translate({ kind: "pow", base: { kind: "var", name: "x" }, exponent: { kind: "var" } })
expect is_text(missing_exp_text) to be yes
expect rean.translate_theorem(42) to be "Theorem: unavailable"
expect rean.explain_proof(42) to be "Proof Walkthrough: unavailable"
expect rean.audit(42).sound to be no

// Translation and validation depth budgets stay aligned.
set deep_node to { kind: "var", name: "x" }
set deep_i to 0
while deep_i < 210
    set deep_node to { kind: "not", operand: deep_node }
    set deep_i to deep_i + 1
end
expect rean.validate_ast(deep_node).valid to be yes
expect contains(rean.translate(deep_node), "maximum AST depth exceeded") to be no
set too_deep_node to deep_node
set deep_j to 0
while deep_j < 60
    set too_deep_node to { kind: "not", operand: too_deep_node }
    set deep_j to deep_j + 1
end
set too_deep_check to rean.validate_ast(too_deep_node)
expect too_deep_check.valid to be no
expect contains(too_deep_check.error, "maximum depth") to be yes

// Proof-step budgets are bounded in both the auditor and the walkthrough.
set huge_steps to []
set huge_i to 0
while huge_i < 2049
    set huge_steps to push(huge_steps, { kind: "tactic_step", tactic: "rfl", explanation: "reflexivity" })
    set huge_i to huge_i + 1
end
set huge_thm to { kind: "theorem", name: "huge_legendre", statement: { kind: "var", name: "x" }, proof_steps: huge_steps }
set huge_audit to rean.audit(huge_thm)
expect huge_audit.sound to be no
expect contains(huge_audit.reason, "maximum step count") to be yes
set huge_walk to rean.explain_proof(huge_thm)
expect contains(huge_walk, "truncated") to be yes
expect length(huge_walk) < 1048576 to be yes

set nil_report to rean.audit(nothing)
expect nil_report.sound to be no
expect nil_report.kernel_verified to be no

set bad_json to rean.deserialize_ast("{not json")
expect bad_json.kind to be "error"
expect bad_json.ok to be no
set empty_json to rean.deserialize_ast("")
expect empty_json.kind to be "error"
set unicode_json to rean.deserialize_ast("{\"kind\":\"var\",\"name\":\"héllo\"}")
expect unicode_json.kind to be "var"
expect unicode_json.name to be "héllo"

set bad_var to rean.validate_ast({ kind: "var" })
expect bad_var.valid to be no
set bad_kind to rean.validate_ast({ kind: "bogus" })
expect bad_kind.valid to be no

set sorry_thm to { kind: "theorem", name: "bad_theorem", params: [], statement: euler_stmt, proof_steps: [ { kind: "tactic_step", tactic: "sorry", explanation: "pretend" } ] }
expect rean.audit(sorry_thm).sound to be no

set lean_src to files_read("lean/euler_totient.lean")
expect contains(lean_src, "theorem euler_totient") to be yes
expect contains(lean_src, "#print axioms euler_totient") to be yes
expect contains(lean_src, "Nat.divisorSum Nat.totient 1 = 1") to be yes
expect contains(lean_src, "Nat.divisorSum Nat.totient 12 = 12") to be yes
expect contains(lean_src, "Nat.divisorSum Nat.totient 7 = 7") to be yes
expect contains(lean_src, "Nat.divisorSum Nat.totient 6 ≠ 5") to be yes
expect contains(lean_src, "sorry") to be no

expect audit_e.sound to be yes
expect audit_p.sound to be yes
expect audit_s.sound to be yes
expect audit_h.sound to be yes
expect audit_b.sound to be yes
expect audit_c.sound to be yes
expect audit_r.sound to be yes
expect audit_l.sound to be yes
expect audit_euler.sound to be yes
expect audit_odd.sound to be yes
expect audit_fib.sound to be yes
expect audit_gcd_fib.sound to be yes
expect audit_legendre.sound to be yes
expect audit_geometric.sound to be yes

expect h_roundtrip.ok to be yes
expect b_roundtrip.ok to be yes
expect c_roundtrip.ok to be yes
expect r_roundtrip.ok to be yes
expect l_roundtrip.ok to be yes
expect euler_roundtrip.ok to be yes
expect odd_roundtrip.ok to be yes
expect fib_roundtrip.ok to be yes
expect gcd_fib_roundtrip.ok to be yes
expect legendre_roundtrip.ok to be yes
expect euclid_lemma_roundtrip.ok to be yes
expect geometric_roundtrip.ok to be yes
expect geometric_ratio_roundtrip.ok to be yes

expect audit_euclid_lemma.sound to be yes
expect audit_euclid_lemma.kernel_verified to be no
expect audit_euclid_lemma.verification to be "structural"
expect contains(audit_euclid_lemma.reason, "euclid_lemma") to be yes
expect contains(audit_euclid_lemma.reason, "structural") to be yes

set euclid_lemma_stmt to euclid_lemma_thm.statement
expect euclid_lemma_stmt.kind to be "forall"
expect euclid_lemma_stmt.param to be "p"
expect euclid_lemma_stmt.type to be "Nat"
expect euclid_lemma_stmt.body.kind to be "forall"
expect euclid_lemma_stmt.body.param to be "a"
expect euclid_lemma_stmt.body.body.kind to be "forall"
expect euclid_lemma_stmt.body.body.param to be "b"
expect euclid_lemma_stmt.body.body.body.kind to be "implies"
expect euclid_lemma_stmt.body.body.body.premise.kind to be "predicate"
expect euclid_lemma_stmt.body.body.body.premise.name to be "Prime"
expect euclid_lemma_stmt.body.body.body.premise.args[0].name to be "p"
set euclid_lemma_dvd to euclid_lemma_stmt.body.body.body.conclusion
expect euclid_lemma_dvd.kind to be "implies"
expect euclid_lemma_dvd.premise.kind to be "predicate"
expect euclid_lemma_dvd.premise.name to be "Dvd"
expect euclid_lemma_dvd.premise.args[0].name to be "p"
expect euclid_lemma_dvd.premise.args[1].name to be "a*b"
expect euclid_lemma_dvd.conclusion.kind to be "or"
expect euclid_lemma_dvd.conclusion.left.name to be "Dvd"
expect euclid_lemma_dvd.conclusion.left.args[1].name to be "a"
expect euclid_lemma_dvd.conclusion.right.name to be "Dvd"
expect euclid_lemma_dvd.conclusion.right.args[1].name to be "b"

expect contains(euclid_lemma_trans, "for every natural number p") to be yes
expect contains(euclid_lemma_trans, "for every natural number a") to be yes
expect contains(euclid_lemma_trans, "for every natural number b") to be yes
expect contains(euclid_lemma_trans, "p is a prime number") to be yes
expect contains(euclid_lemma_trans, "p divides a*b") to be yes
expect contains(euclid_lemma_trans, "either p divides a or p divides b") to be yes

set euclid_lemma_walk to rean.explain_proof(euclid_lemma_thm)
expect contains(euclid_lemma_walk, "by_cases hpa") to be yes
expect contains(euclid_lemma_walk, "Nat.Coprime p a") to be yes
expect contains(euclid_lemma_walk, "gcd p a") to be yes
expect contains(euclid_lemma_walk, "Nat.Coprime.dvd_of_dvd_mul_left") to be yes
expect contains(euclid_lemma_walk, "Or.inr") to be yes
expect contains(euclid_lemma_walk, "Q.E.D.") to be yes

set euclid_lemma_lean_src to files_read("lean/euclid_lemma.lean")
expect contains(euclid_lemma_lean_src, "def Prime") to be yes
expect contains(euclid_lemma_lean_src, "theorem coprime_of_not_dvd") to be yes
expect contains(euclid_lemma_lean_src, "Nat.gcd_dvd_left") to be yes
expect contains(euclid_lemma_lean_src, "Nat.gcd_dvd_right") to be yes
expect contains(euclid_lemma_lean_src, "Nat.Coprime.dvd_of_dvd_mul_left") to be yes
expect contains(euclid_lemma_lean_src, "theorem euclid_lemma") to be yes
expect contains(euclid_lemma_lean_src, "theorem euclid_lemma_forall") to be yes
expect contains(euclid_lemma_lean_src, "Nat.Prime p → p ∣ a*b → p ∣ a ∨ p ∣ b") to be yes
expect contains(euclid_lemma_lean_src, "#print axioms euclid_lemma") to be yes
expect contains(euclid_lemma_lean_src, "sorry") to be no
expect contains(euclid_lemma_lean_src, "admit") to be no
expect contains(euclid_lemma_lean_src, "sorryAx") to be no

set geometric_audit to rean.audit(geometric_thm)
expect geometric_audit.sound to be yes
expect geometric_audit.kernel_verified to be no
expect geometric_audit.verification to be "structural"
expect contains(geometric_audit.reason, "geometric_series") to be yes
expect contains(geometric_audit.reason, "structural") to be yes
expect contains(geometric_audit.reason, "kernel-verified") to be no

set geometric_stmt to geometric_thm.statement
expect geometric_stmt.kind to be "forall"
expect geometric_stmt.param to be "q"
expect geometric_stmt.type to be "R"
expect geometric_stmt.body.kind to be "forall"
expect geometric_stmt.body.param to be "n"
expect geometric_stmt.body.type to be "Nat"
expect geometric_stmt.body.body.kind to be "equals"
expect geometric_stmt.body.body.left.kind to be "mul"
expect geometric_stmt.body.body.left.left.name to be "q - 1"
expect geometric_stmt.body.body.left.right.kind to be "sum_range"
expect geometric_stmt.body.body.left.right.binder to be "i"
expect geometric_stmt.body.body.left.right.domain.name to be "range n"
expect geometric_stmt.body.body.left.right.body.kind to be "pow"
expect geometric_stmt.body.body.left.right.body.base.name to be "q"
expect geometric_stmt.body.body.left.right.body.exponent.name to be "i"
expect geometric_stmt.body.body.right.name to be "q^n - 1"
expect rean.validate_ast(geometric_stmt).valid to be yes

set geometric_scaled to geometric.get_scaled_geometric_sum()
expect geometric_scaled.kind to be "mul"
expect rean.validate_ast(geometric_scaled).valid to be yes

set geometric_walk to rean.explain_proof(geometric_thm)
expect contains(geometric_walk, "intro q n") to be yes
expect contains(geometric_walk, "induction n with") to be yes
expect contains(geometric_walk, "rw [geomSum, CR.mul_add, ih, sub_one_mul_pow]") to be yes
expect contains(geometric_walk, "sub_one_mul_pow") to be yes
expect contains(geometric_walk, "exact sub_one_add_sub") to be yes
expect contains(geometric_walk, "Q.E.D.") to be yes
expect contains(geometric_walk, "Finset.sum_range_succ") to be no
expect contains(geometric_walk, "Finset.mul_sum") to be no
expect contains(geometric_walk, "[field_simp]") to be no
expect contains(geometric_walk, "[ring]") to be no

set geometric_ratio_stmt to geometric_ratio_thm.statement
expect geometric_ratio_thm.name to be "geometric_series_ratio_ne_one"
expect geometric_ratio_stmt.kind to be "forall"
expect geometric_ratio_stmt.param to be "q"
expect geometric_ratio_stmt.type to be "F"
expect geometric_ratio_stmt.body.kind to be "forall"
expect geometric_ratio_stmt.body.param to be "n"
expect geometric_ratio_stmt.body.body.kind to be "implies"
expect geometric_ratio_stmt.body.body.premise.kind to be "not"
expect geometric_ratio_stmt.body.body.conclusion.kind to be "equals"
expect geometric_ratio_stmt.body.body.conclusion.left.kind to be "sum_range"
expect geometric_ratio_stmt.body.body.conclusion.left.binder to be "i"
expect geometric_ratio_stmt.body.body.conclusion.left.domain.name to be "range n"
expect geometric_ratio_stmt.body.body.conclusion.left.body.kind to be "pow"
expect geometric_ratio_stmt.body.body.conclusion.left.body.base.name to be "q"
expect geometric_ratio_stmt.body.body.conclusion.left.body.exponent.name to be "i"
expect geometric_ratio_stmt.body.body.conclusion.right.name to be "(q^n - 1) / (q - 1)"

set geometric_ratio_walk to rean.explain_proof(geometric_ratio_thm)
expect contains(geometric_ratio_walk, "apply geometric_series_ratio q n") to be yes
expect contains(geometric_ratio_walk, "sub_add_cancel") to be yes
expect contains(geometric_ratio_walk, "Q.E.D.") to be yes
expect contains(geometric_ratio_walk, "[field_simp]") to be no
expect contains(geometric_ratio_walk, "[ring]") to be no

set geometric_reusable_lemmas to geometric.get_lemmas()
expect is_list(geometric_reusable_lemmas) to be yes
expect length(geometric_reusable_lemmas) to be 2
expect contains(geometric_reusable_lemmas[0].tactic, "geomSum_succ") to be yes
expect contains(geometric_reusable_lemmas[0].explanation, "geomSum_succ") to be yes
expect contains(geometric_reusable_lemmas[1].tactic, "pow_succ_reusable") to be yes

set geometric_lean_src to files_read("lean/geometric_series.lean")
expect contains(geometric_lean_src, "class CommRing") to be yes
expect contains(geometric_lean_src, "class Field") to be yes
expect contains(geometric_lean_src, "def geomSum") to be yes
expect contains(geometric_lean_src, "theorem geomSum_succ") to be yes
expect contains(geometric_lean_src, "theorem pow_succ_reusable") to be yes
expect contains(geometric_lean_src, "theorem sub_one_mul_pow") to be yes
expect contains(geometric_lean_src, "theorem geomSum_mul") to be yes
expect contains(geometric_lean_src, "theorem geometric_series") to be yes
expect contains(geometric_lean_src, "theorem geometric_series_ne_one") to be yes
expect contains(geometric_lean_src, "theorem geometric_series_forall") to be yes
expect contains(geometric_lean_src, "theorem geometric_series_ratio") to be yes
expect contains(geometric_lean_src, "theorem geometric_series_ratio_ne_one") to be yes
expect contains(geometric_lean_src, "theorem geometric_series_int") to be yes
expect contains(geometric_lean_src, "theorem geometric_series_rat") to be yes
expect contains(geometric_lean_src, "#print axioms geometric_series") to be yes
expect contains(geometric_lean_src, "rw [geomSum, CR.mul_zero, CR.pow_zero]") to be yes
expect contains(geometric_lean_src, "rw [geomSum, CR.mul_add, ih, sub_one_mul_pow]") to be yes
expect contains(geometric_lean_src, "exact sub_one_add_sub (q ^ n) (q ^ (n + 1))") to be yes
expect contains(geometric_lean_src, "apply eq_div_of_mul_eq hq") to be yes
expect contains(geometric_lean_src, "rw [FR.mul_comm]") to be yes
expect contains(geometric_lean_src, "exact geomSum_mul q n") to be yes
expect contains(geometric_lean_src, "apply geometric_series_ratio q n") to be yes
expect contains(geometric_lean_src, "Lean.collectAxioms") to be yes
expect contains(geometric_lean_src, "unexpected axioms") to be yes
expect contains(geometric_lean_src, "geomSum (2 : Int) 5 = 31") to be yes
expect contains(geometric_lean_src, "geomSum (2 : Int) 3 ≠ 8") to be yes
expect contains(geometric_lean_src, "sorry") to be no
expect contains(geometric_lean_src, "admit") to be no
expect contains(geometric_lean_src, "sorryAx") to be no
expect contains(geometric_lean_src, "native_decide") to be no
expect contains(geometric_lean_src, "implemented_by") to be no
expect contains(geometric_lean_src, "ofReduceBool") to be no

set geometric_unsafe_domain to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "q" } })
expect geometric_unsafe_domain.valid to be no
expect contains(geometric_unsafe_domain.error, "sum_range") to be yes
expect contains(geometric_unsafe_domain.error, "domain") to be yes

set geometric_unsafe_var_domain to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "var", name: "../escape" }, body: { kind: "var", name: "q" } })
expect geometric_unsafe_var_domain.valid to be no

set geometric_safe_range_domain to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "q" } })
expect geometric_safe_range_domain.valid to be yes

set geometric_safe_numeric_domain to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "{0, 1, 2}" }, body: { kind: "var", name: "q" } })
expect geometric_safe_numeric_domain.valid to be yes

set geometric_bad_domain_theorem to { kind: "theorem", name: "bad_geometric", statement: { kind: "sum_range", binder: "i", domain: { kind: "const", name: "../../etc/passwd" }, body: { kind: "var", name: "q" } }, proof_steps: [] }
set geometric_bad_domain_text to rean.translate_theorem(geometric_bad_domain_theorem)
expect contains(geometric_bad_domain_text, "invalid statement") to be yes
expect contains(geometric_bad_domain_text, "../../etc/passwd") to be no

set geometric_escaped to rean.escape_html("<script>alert('x') & y</script>")
expect contains(geometric_escaped, "<script>") to be no
expect contains(geometric_escaped, "&lt;script&gt;") to be yes
expect contains(geometric_escaped, "&amp;") to be yes
expect contains(geometric_escaped, "&#39;") to be yes

set geometric_shared_node to { kind: "var", name: "q" }
set geometric_shared_i to 0
while geometric_shared_i < 20
    set geometric_shared_node to { kind: "and", left: geometric_shared_node, right: geometric_shared_node }
    set geometric_shared_i to geometric_shared_i + 1
end
expect contains(rean.translate(geometric_shared_node), "maximum AST node budget exceeded") to be yes

expect files_read("modules/GeometricSeries.rb") to be files_read("theorems/geometric_series.rb")

set sos_audit to rean.audit(sos_thm)
expect sos_audit.sound to be yes
expect sos_audit.kernel_verified to be no
expect sos_audit.verification to be "structural"
expect contains(sos_audit.reason, "sum_of_squares_formula") to be yes

set sos_stmt to sos_thm.statement
expect sos_stmt.kind to be "forall"
expect sos_stmt.param to be "n"
expect sos_stmt.type to be "Nat"
expect sos_stmt.body.kind to be "equals"
expect sos_stmt.body.left.kind to be "mul"
expect sos_stmt.body.left.left.name to be "6"
expect sos_stmt.body.left.right.kind to be "sum_range"
expect sos_stmt.body.left.right.binder to be "i"
expect sos_stmt.body.left.right.domain.name to be "range n"
expect sos_stmt.body.left.right.body.kind to be "pow"
expect sos_stmt.body.left.right.body.base.name to be "i + 1"
expect sos_stmt.body.left.right.body.exponent.name to be "2"
expect sos_stmt.body.right.kind to be "var"
expect sos_stmt.body.right.name to be "n * (n + 1) * (2 * n + 1)"

set sos_div_stmt to sos_div_thm.statement
expect sos_div_stmt.kind to be "forall"
expect sos_div_stmt.body.kind to be "equals"
expect sos_div_stmt.body.left.kind to be "sum_range"
expect sos_div_stmt.body.right.name to be "n * (n + 1) * (2 * n + 1) / 6"

set sos_walk to rean.explain_proof(sos_thm)
expect contains(sos_walk, "induction n with") to be yes
expect contains(sos_walk, "sumSq_succ") to be yes
expect contains(sos_walk, "Nat.mul_add") to be yes
expect contains(sos_walk, "ring_nf") to be yes
expect contains(sos_walk, "succ_polynomial_identity") to be yes
expect contains(sos_walk, "grind") to be yes
expect contains(sos_walk, "Q.E.D.") to be yes

set sos_lean_src to files_read("lean/sum_of_squares_formula.lean")
expect contains(sos_lean_src, "def sumSq") to be yes
expect contains(sos_lean_src, "theorem sumSq_succ") to be yes
expect contains(sos_lean_src, "theorem succ_polynomial_identity") to be yes
expect contains(sos_lean_src, "theorem six_mul_sumSq") to be yes
expect contains(sos_lean_src, "theorem sumSq_eq_div") to be yes
expect contains(sos_lean_src, "theorem sum_of_squares_formula ") to be yes
expect contains(sos_lean_src, "theorem sum_of_squares_formula_div") to be yes
expect contains(sos_lean_src, "theorem sum_of_squares_formula_list") to be yes
expect contains(sos_lean_src, "theorem sum_of_squares_formula_forall") to be yes
expect contains(sos_lean_src, "#print axioms sum_of_squares_formula") to be yes
expect contains(sos_lean_src, "#print axioms sum_of_squares_formula_forall") to be yes
expect contains(sos_lean_src, "Lean.collectAxioms") to be yes
expect contains(sos_lean_src, "unexpected axioms") to be yes
expect contains(sos_lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
expect contains(sos_lean_src, "ring_nf") to be yes
expect contains(sos_lean_src, "sumSq 5 = 55") to be yes
expect contains(sos_lean_src, "sumSq 10 = 385") to be yes
expect contains(sos_lean_src, "sumSq 5 ≠ 54") to be yes
expect contains(sos_lean_src, "sumSq 10 ≠ 384") to be yes
expect contains(sos_lean_src, "sorry") to be no
expect contains(sos_lean_src, "admit") to be no
expect contains(sos_lean_src, "sorryAx") to be no
expect contains(sos_lean_src, "native_decide") to be no
expect contains(sos_lean_src, "implemented_by") to be no
expect contains(sos_lean_src, "ofReduceBool") to be no

expect files_read("modules/SumOfSquaresFormula.rb") to be files_read("theorems/sum_of_squares_formula.rb")

set tri_audit to rean.audit(tri_thm)
expect tri_audit.sound to be yes
expect tri_audit.kernel_verified to be no
expect tri_audit.verification to be "structural"
expect contains(tri_audit.reason, "triangular_number") to be yes
expect contains(tri_audit.reason, "structural") to be yes

set tri_stmt to tri_thm.statement
expect tri_stmt.kind to be "forall"
expect tri_stmt.param to be "n"
expect tri_stmt.type to be "Nat"
expect tri_stmt.body.kind to be "equals"
expect tri_stmt.body.left.kind to be "mul"
expect tri_stmt.body.left.left.name to be "2"
expect tri_stmt.body.left.right.kind to be "sum_range"
expect tri_stmt.body.left.right.binder to be "i"
expect tri_stmt.body.left.right.domain.name to be "range n"
expect tri_stmt.body.left.right.body.name to be "i + 1"
expect tri_stmt.body.right.kind to be "var"
expect tri_stmt.body.right.name to be "n * (n + 1)"

set tri_div_stmt to tri_div_thm.statement
expect tri_div_stmt.kind to be "forall"
expect tri_div_stmt.body.kind to be "equals"
expect tri_div_stmt.body.left.kind to be "sum_range"
expect tri_div_stmt.body.right.kind to be "floor_div"
expect tri_div_stmt.body.right.numerator.name to be "n * (n + 1)"
expect tri_div_stmt.body.right.denominator.name to be "2"

set tri_walk to rean.explain_proof(tri_thm)
expect contains(tri_walk, "induction n with") to be yes
expect contains(tri_walk, "triSum_succ") to be yes
expect contains(tri_walk, "Nat.sum_range_succ") to be yes
expect contains(tri_walk, "Nat.mul_add") to be yes
expect contains(tri_walk, "triangular_succ_identity") to be yes
expect contains(tri_walk, "Q.E.D.") to be yes

set tri_lean_src to files_read("lean/triangular_number.lean")
expect contains(tri_lean_src, "def triSum") to be yes
expect contains(tri_lean_src, "theorem triSum_succ") to be yes
expect contains(tri_lean_src, "theorem triangular_succ_identity") to be yes
expect contains(tri_lean_src, "theorem two_mul_triSum") to be yes
expect contains(tri_lean_src, "theorem triSum_eq_div") to be yes
expect contains(tri_lean_src, "theorem triangular_number ") to be yes
expect contains(tri_lean_src, "theorem triangular_number_div") to be yes
expect contains(tri_lean_src, "theorem triangular_number_list") to be yes
expect contains(tri_lean_src, "theorem triangular_number_forall") to be yes
expect contains(tri_lean_src, "Nat.sum_range_succ") to be yes
expect contains(tri_lean_src, "#print axioms triangular_number") to be yes
expect contains(tri_lean_src, "#print axioms triangular_number_forall") to be yes
expect contains(tri_lean_src, "import Lean.Elab.Command") to be yes
expect contains(tri_lean_src, "Lean.collectAxioms") to be yes
expect contains(tri_lean_src, "unexpected axioms") to be yes
expect contains(tri_lean_src, "``TriangularNumber.triangular_number") to be yes
expect contains(tri_lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
expect contains(tri_lean_src, "triSum 5 = 15") to be yes
expect contains(tri_lean_src, "triSum 10 = 55") to be yes
expect contains(tri_lean_src, "triSum 5 ≠ 14") to be yes
expect contains(tri_lean_src, "triSum 10 ≠ 54") to be yes
expect contains(tri_lean_src, "sorry") to be no
expect contains(tri_lean_src, "admit") to be no
expect contains(tri_lean_src, "sorryAx") to be no
expect contains(tri_lean_src, "native_decide") to be no
expect contains(tri_lean_src, "implemented_by") to be no
expect contains(tri_lean_src, "ofReduceBool") to be no
expect contains(tri_lean_src, "axiom ") to be no
expect contains(tri_lean_src, "constant ") to be no
expect contains(tri_lean_src, "opaque ") to be no
expect contains(tri_lean_src, "unsafe ") to be no
expect contains(tri_lean_src, "extern ") to be no
expect files_read("modules/TriangularNumber.rb") to be files_read("theorems/triangular_number.rb")
expect rean.verify_roundtrip_ast(tri_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(tri_div_thm.statement).ok to be yes

set pyth_triples_audit to rean.audit(pyth_triples_thm)
expect pyth_triples_audit.sound to be yes
expect pyth_triples_audit.kernel_verified to be no
expect pyth_triples_audit.verification to be "structural"
expect contains(pyth_triples_audit.reason, "pythagorean_triples") to be yes
expect contains(pyth_triples_audit.reason, "structural") to be yes

set pyth_triples_stmt to pyth_triples_thm.statement
expect pyth_triples_stmt.kind to be "forall"
expect pyth_triples_stmt.param to be "a"
expect pyth_triples_stmt.type to be "Nat"
expect pyth_triples_stmt.body.param to be "b"
expect pyth_triples_stmt.body.body.param to be "c"
expect pyth_triples_stmt.body.body.body.premise.kind to be "greater_than"
expect pyth_triples_stmt.body.body.body.conclusion.conclusion.conclusion.premise.kind to be "predicate"
expect pyth_triples_stmt.body.body.body.conclusion.conclusion.conclusion.premise.name to be "Nat.Coprime"

set pyth_biconditional to pyth_triples_stmt.body.body.body.conclusion.conclusion.conclusion.conclusion
set pyth_forward to pyth_biconditional.left
set pyth_conditions to pyth_forward.conclusion.body.body
set pyth_legs to pyth_conditions.left.left.left.left
expect pyth_legs.kind to be "or"
expect pyth_legs.left.kind to be "and"
expect pyth_legs.right.kind to be "and"
expect pyth_legs.right.left.kind to be "equals"
expect pyth_legs.right.left.left.name to be "a"
expect pyth_legs.right.left.right.name to be "2 * m * n"
expect pyth_legs.right.right.kind to be "equals"
expect pyth_legs.right.right.left.name to be "b"
expect pyth_legs.right.right.right.name to be "m ^ 2 - n ^ 2"

set pyth_triples_walk to rean.explain_proof(pyth_triples_thm)
expect contains(pyth_triples_walk, "constructor") to be yes
expect contains(pyth_triples_walk, "not_both_even") to be yes
expect contains(pyth_triples_walk, "not_both_odd") to be yes
expect contains(pyth_triples_walk, "even_or_odd") to be yes
expect contains(pyth_triples_walk, "coprime_mul_eq_sq") to be yes
expect contains(pyth_triples_walk, "Nat.mul_self_inj") to be yes
expect contains(pyth_triples_walk, "Nat.Coprime.eq_one_of_dvd") to be yes
expect contains(pyth_triples_walk, "Nat.sub_add_cancel") to be yes
expect contains(pyth_triples_walk, "grind") to be yes
expect contains(pyth_triples_walk, "Q.E.D.") to be yes

say "  Lean kernel verification: delegated to the external gate (source shape checked here)."
set pyth_triples_lean_src to files_read("lean/pythagorean_triples.lean")
expect contains(pyth_triples_lean_src, "def Even") to be yes
expect contains(pyth_triples_lean_src, "def Odd") to be yes
expect contains(pyth_triples_lean_src, "theorem pythagorean_triples") to be yes
expect contains(pyth_triples_lean_src, "Nat.Coprime") to be yes
expect contains(pyth_triples_lean_src, "Nat.mul_self_inj") to be yes
expect contains(pyth_triples_lean_src, "Nat.Coprime.eq_one_of_dvd") to be yes
expect contains(pyth_triples_lean_src, "Nat.sub_add_cancel") to be yes
expect contains(pyth_triples_lean_src, "grind") to be yes
expect contains(pyth_triples_lean_src, "#print axioms pythagorean_triples") to be yes
expect contains(pyth_triples_lean_src, "Lean.collectAxioms") to be yes
expect contains(pyth_triples_lean_src, "unexpected axioms") to be yes
expect contains(pyth_triples_lean_src, "sorry") to be no
expect contains(pyth_triples_lean_src, "admit") to be no
expect contains(pyth_triples_lean_src, "sorryAx") to be no
expect contains(pyth_triples_lean_src, "native_decide") to be no
expect contains(pyth_triples_lean_src, "implemented_by") to be no
expect files_read("modules/PythagoreanTriples.rb") to be files_read("theorems/pythagorean_triples.rb")

expect rean.verify_roundtrip_ast(e_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(p_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(s_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(odd_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(nicomachus_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(fib_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(gcd_fib_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(legendre_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(geometric_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(geometric_ratio_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(sos_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(sos_div_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(pyth_triples_thm.statement).ok to be yes

// Constructive Chinese Remainder Theorem source and AST roundtrips
set crt_thm_lean_src to files_read("lean/chinese_remainder_theorem.lean")
expect contains(crt_thm_lean_src, "theorem chinese_remainder_theorem") to be yes
expect contains(crt_thm_lean_src, "theorem chinese_remainder_theorem_unique") to be yes
expect contains(crt_thm_lean_src, "def crtWitness") to be yes
expect contains(crt_thm_lean_src, "bezout") to be yes
expect contains(crt_thm_lean_src, "Nat.Coprime") to be yes
expect contains(crt_thm_lean_src, "#print axioms chinese_remainder_theorem") to be yes
expect contains(crt_thm_lean_src, "Lean.collectAxioms") to be yes
expect contains(crt_thm_lean_src, "unexpected axioms") to be yes
expect contains(crt_thm_lean_src, "sorry") to be no
expect contains(crt_thm_lean_src, "admit") to be no
expect files_read("modules/ChineseRemainderTheorem.rb") to be files_read("theorems/chinese_remainder_theorem.rb")
expect rean.verify_roundtrip_ast(crt_thm_existence.statement).ok to be yes
expect rean.verify_roundtrip_ast(crt_thm_uniqueness.statement).ok to be yes
expect crt_thm_roundtrip.ok to be yes
expect crt_thm_unique_roundtrip.ok to be yes

set crt_thm_empty_roundtrip to rean.verify_roundtrip_ast(nothing)
expect crt_thm_empty_roundtrip.ok to be no
expect contains(crt_thm_empty_roundtrip.reason, "empty") to be yes

set crt_thm_scalar_roundtrip to rean.verify_roundtrip_ast("not an AST node")
expect crt_thm_scalar_roundtrip.ok to be no
expect contains(crt_thm_scalar_roundtrip.reason, "not a record") to be yes

set crt_thm_unknown_roundtrip to rean.verify_roundtrip_ast({ kind: "mod", left: { kind: "var", name: "x" }, right: { kind: "var", name: "m" } })
expect crt_thm_unknown_roundtrip.ok to be no
expect contains(crt_thm_unknown_roundtrip.reason, "Unrecognized AST node kind") to be yes

set crt_thm_missing_body_roundtrip to rean.verify_roundtrip_ast({ kind: "forall", param: "m", type: "Nat" })
expect crt_thm_missing_body_roundtrip.ok to be no
expect contains(crt_thm_missing_body_roundtrip.reason, "missing body") to be yes

set crt_thm_bad_statement to { kind: "forall", param: "m", type: "Nat", body: { kind: "exists", param: "x", type: "Nat", body: { kind: "mod", left: { kind: "var", name: "x" }, right: { kind: "var", name: "m" } } } }
set crt_thm_bad_theorem to { kind: "theorem", name: "bad_chinese_remainder", params: ["m : Nat"], statement: crt_thm_bad_statement, proof_steps: [ { kind: "tactic_step", tactic: "rfl", explanation: "reflexivity" } ] }
expect rean.validate_ast(crt_thm_bad_statement).valid to be no
expect rean.audit(crt_thm_bad_theorem).sound to be no

set crt_thm_missing_right to { kind: "and", left: crt_thm_existence.statement.body.body.body.body.conclusion.body.left }
expect rean.validate_ast(crt_thm_missing_right).valid to be no
expect contains(rean.validate_ast(crt_thm_missing_right).error, "missing left or right operand") to be yes

set crt_thm_ledger to files_read("docs/OUT_OF_SCOPE_FINDINGS_LEDGER.md")
expect contains(crt_thm_ledger, "[BLOCKED_BY_CORE]") to be yes
expect contains(crt_thm_ledger, "ChineseRemainderTheorem") to be yes
expect contains(crt_thm_ledger, "mod") to be yes


// 16. Irrationality of the Square Root of a Prime Translation, Proof & AST Roundtrip
say "[16/16] Testing irrationality of the square root of a prime..."
set sqrt_prime_thm to sqrt_prime.get_theorem()
set sqrt_prime_trans to rean.translate_theorem(sqrt_prime_thm)
say "  Translation: " + sqrt_prime_trans
say rean.explain_proof(sqrt_prime_thm)
set sqrt_prime_roundtrip to sqrt_prime.verify_roundtrip()
say "  AST roundtrip: " + sqrt_prime_roundtrip.reason

expect sqrt_prime_thm.name to be "sqrt_prime_irrational"
expect sqrt_prime_thm.params[0] to be "p : Nat"
expect sqrt_prime_thm.params[1] to be "hp : Nat.Prime p"
set sqrt_prime_stmt to sqrt_prime_thm.statement
expect sqrt_prime_stmt.kind to be "forall"
expect sqrt_prime_stmt.param to be "p"
expect sqrt_prime_stmt.type to be "Nat"
expect sqrt_prime_stmt.body.kind to be "implies"
expect sqrt_prime_stmt.body.premise.kind to be "predicate"
expect sqrt_prime_stmt.body.premise.name to be "Prime"
expect sqrt_prime_stmt.body.premise.args[0].name to be "p"
expect sqrt_prime_stmt.body.conclusion.kind to be "not"
set sqrt_prime_exists_a to sqrt_prime_stmt.body.conclusion.operand
expect sqrt_prime_exists_a.kind to be "exists"
expect sqrt_prime_exists_a.param to be "a"
set sqrt_prime_exists_b to sqrt_prime_exists_a.body
expect sqrt_prime_exists_b.kind to be "exists"
expect sqrt_prime_exists_b.param to be "b"
set sqrt_prime_conjunction to sqrt_prime_exists_b.body
expect sqrt_prime_conjunction.kind to be "and"
expect sqrt_prime_conjunction.left.kind to be "and"
expect sqrt_prime_conjunction.left.left.kind to be "predicate"
expect sqrt_prime_conjunction.left.left.name to be "Nat.Coprime"
expect sqrt_prime_conjunction.left.left.args[0].name to be "a"
expect sqrt_prime_conjunction.left.left.args[1].name to be "b"
expect sqrt_prime_conjunction.left.right.kind to be "greater_than"
expect sqrt_prime_conjunction.left.right.left.name to be "b"
expect sqrt_prime_conjunction.left.right.right.name to be "0"
expect sqrt_prime_conjunction.right.kind to be "equals"
expect sqrt_prime_conjunction.right.left.name to be "a*a"
expect sqrt_prime_conjunction.right.right.name to be "p*b*b"

expect sqrt_prime_roundtrip.ok to be yes
set sqrt_prime_audit to rean.audit(sqrt_prime_thm)
expect sqrt_prime_audit.sound to be yes
expect sqrt_prime_audit.kernel_verified to be no
expect sqrt_prime_audit.verification to be "structural"
expect contains(sqrt_prime_audit.reason, "sqrt_prime_irrational") to be yes
expect contains(sqrt_prime_trans, "for every natural number p") to be yes
expect contains(sqrt_prime_trans, "p is a prime number") to be yes
expect contains(sqrt_prime_trans, "a and b are coprime") to be yes
expect contains(sqrt_prime_trans, "b is greater than 0") to be yes
expect contains(sqrt_prime_trans, "a*a is equal to p*b*b") to be yes

set sqrt_prime_walk to rean.explain_proof(sqrt_prime_thm)
expect contains(sqrt_prime_walk, "Nat.Coprime a b") to be yes
expect contains(sqrt_prime_walk, "euclid_lemma") to be yes
expect contains(sqrt_prime_walk, "Nat.mul_left_cancel") to be yes
expect contains(sqrt_prime_walk, "Nat.dvd_gcd") to be yes
expect contains(sqrt_prime_walk, "Nat.dvd_one") to be yes
expect contains(sqrt_prime_walk, "omega") to be yes
expect contains(sqrt_prime_walk, "Q.E.D.") to be yes

set sqrt_prime_general_thm to sqrt_prime.get_general_theorem()
expect sqrt_prime_general_thm.name to be "sqrt_prime_irrational_general"
set sqrt_prime_general_stmt to sqrt_prime_general_thm.statement
expect sqrt_prime_general_stmt.body.conclusion.operand.body.body.kind to be "and"
expect sqrt_prime_general_stmt.body.conclusion.operand.body.body.left.kind to be "greater_than"
expect sqrt_prime_general_stmt.body.conclusion.operand.body.body.right.kind to be "equals"
expect sqrt_prime_general_stmt.body.conclusion.operand.body.body.right.left.name to be "a*a"
expect sqrt_prime_general_stmt.body.conclusion.operand.body.body.right.right.name to be "p*b*b"
expect sqrt_prime.verify_general_roundtrip().ok to be yes

set sqrt_prime_lean_src to files_read("lean/sqrt_prime_irrational.lean")
expect contains(sqrt_prime_lean_src, "def Prime") to be yes
expect contains(sqrt_prime_lean_src, "theorem coprime_of_not_dvd") to be yes
expect contains(sqrt_prime_lean_src, "theorem euclid_lemma") to be yes
expect contains(sqrt_prime_lean_src, "Nat.gcd_dvd_left") to be yes
expect contains(sqrt_prime_lean_src, "Nat.gcd_dvd_right") to be yes
expect contains(sqrt_prime_lean_src, "Nat.Coprime.dvd_of_dvd_mul_left") to be yes
expect contains(sqrt_prime_lean_src, "Nat.mul_left_cancel") to be yes
expect contains(sqrt_prime_lean_src, "Nat.dvd_gcd") to be yes
expect contains(sqrt_prime_lean_src, "Nat.dvd_one") to be yes
expect contains(sqrt_prime_lean_src, "theorem sqrt_prime_irrational") to be yes
expect contains(sqrt_prime_lean_src, "theorem sqrt_prime_irrational_general") to be yes
expect contains(sqrt_prime_lean_src, "theorem sqrt_prime_irrational_forall") to be yes
expect contains(sqrt_prime_lean_src, "#print axioms sqrt_prime_irrational") to be yes
expect contains(sqrt_prime_lean_src, "#print axioms sqrt_prime_irrational_forall") to be yes
expect contains(sqrt_prime_lean_src, "sorry") to be no
expect contains(sqrt_prime_lean_src, "admit") to be no
expect contains(sqrt_prime_lean_src, "sorryAx") to be no
expect files_read("modules/SqrtPrimeIrrational.rb") to be files_read("theorems/sqrt_prime_irrational.rb")

// 17. Euclidean Division Algorithm Translation, Proof & AST Roundtrip
say "[17/17] Testing the Euclidean division algorithm..."
set euclidean_thm to euclidean_division.get_theorem()
set euclidean_trans to rean.translate_theorem(euclidean_thm)
say "  Translation: " + euclidean_trans
say rean.explain_proof(euclidean_thm)
set euclidean_roundtrip to euclidean_division.verify_roundtrip()
say "  AST roundtrip: " + euclidean_roundtrip.reason

expect euclidean_thm.kind to be "theorem"
expect euclidean_thm.name to be "euclidean_division"
expect euclidean_thm.params[0] to be "a : Nat"
expect euclidean_thm.params[1] to be "b : Nat"
expect is_list(euclidean_thm.proof_steps) to be yes
expect length(euclidean_thm.proof_steps) to be 4
expect euclidean_thm.proof_steps[0].tactic to be "intro a b hb"
expect contains(euclidean_thm.proof_steps[1].tactic, "a / b") to be yes
expect contains(euclidean_thm.proof_steps[2].tactic, "Nat.div_add_mod") to be yes
expect contains(euclidean_thm.proof_steps[3].tactic, "Nat.mod_lt") to be yes

set euclidean_stmt to euclidean_thm.statement
expect euclidean_stmt.kind to be "forall"
expect euclidean_stmt.param to be "a"
expect euclidean_stmt.type to be "Nat"
expect euclidean_stmt.body.kind to be "forall"
expect euclidean_stmt.body.param to be "b"
expect euclidean_stmt.body.type to be "Nat"
set euclidean_implication to euclidean_stmt.body.body
expect euclidean_implication.kind to be "implies"
expect euclidean_implication.premise.kind to be "greater_than"
expect euclidean_implication.premise.left.name to be "b"
expect euclidean_implication.premise.right.name to be "0"
set euclidean_exists_q to euclidean_implication.conclusion
expect euclidean_exists_q.kind to be "exists"
expect euclidean_exists_q.param to be "q"
expect euclidean_exists_q.type to be "Nat"
set euclidean_exists_r to euclidean_exists_q.body
expect euclidean_exists_r.kind to be "exists"
expect euclidean_exists_r.param to be "r"
expect euclidean_exists_r.type to be "Nat"
set euclidean_both to euclidean_exists_r.body
expect euclidean_both.kind to be "and"
expect euclidean_both.left.kind to be "equals"
expect euclidean_both.left.left.name to be "a"
expect euclidean_both.left.right.name to be "b * q + r"
expect euclidean_both.right.kind to be "greater_than"
expect euclidean_both.right.left.name to be "b"
expect euclidean_both.right.right.name to be "r"

set euclidean_quotient to euclidean_division.get_quotient_witness()
expect euclidean_quotient.kind to be "var"
expect euclidean_quotient.name to be "a / b"
set euclidean_remainder to euclidean_division.get_remainder_witness()
expect euclidean_remainder.kind to be "var"
expect euclidean_remainder.name to be "a % b"
set euclidean_witness_decomposition to euclidean_division.get_witness_decomposition()
expect euclidean_witness_decomposition.kind to be "equals"
expect euclidean_witness_decomposition.right.name to be "b * (a / b) + a % b"
expect rean.validate_ast(euclidean_witness_decomposition).valid to be yes

set euclidean_divisor_invariant to euclidean_division.get_divisor_nonzero_invariant()
expect euclidean_divisor_invariant.kind to be "greater_than"
expect euclidean_divisor_invariant.left.name to be "b"
expect euclidean_divisor_invariant.right.name to be "0"
set euclidean_bound_invariant to euclidean_division.get_remainder_bound_invariant()
expect euclidean_bound_invariant.kind to be "greater_than"
expect euclidean_bound_invariant.left.name to be "b"
expect euclidean_bound_invariant.right.name to be "r"
set euclidean_residual_invariant to euclidean_division.get_residual_invariant()
expect euclidean_residual_invariant.kind to be "greater_than"
expect euclidean_residual_invariant.left.name to be "b"
expect euclidean_residual_invariant.right.name to be "r"
set euclidean_invariants to euclidean_division.get_invariants()
expect euclidean_invariants.kind to be "and"
expect euclidean_invariants.left.kind to be "greater_than"
expect euclidean_invariants.right.kind to be "greater_than"
set euclidean_invariant_report to euclidean_division.verify_invariants()
expect euclidean_invariant_report.ok to be yes
expect euclidean_invariant_report.divisor_nonzero to be yes
expect euclidean_invariant_report.remainder_bound to be yes
expect euclidean_invariant_report.decomposition to be yes
expect contains(euclidean_invariant_report.reason, "divisor-nonzero") to be yes
expect contains(euclidean_invariant_report.reason, "remainder bound") to be yes

set euclidean_unique_thm to euclidean_division.get_uniqueness_theorem()
expect euclidean_unique_thm.kind to be "theorem"
expect euclidean_unique_thm.name to be "euclidean_division_unique"
expect euclidean_unique_thm.params[0] to be "a : Nat"
expect euclidean_unique_thm.params[1] to be "b : Nat"
expect euclidean_unique_thm.params[2] to be "q1 : Nat"
expect euclidean_unique_thm.params[3] to be "r1 : Nat"
expect euclidean_unique_thm.params[4] to be "q2 : Nat"
expect euclidean_unique_thm.params[5] to be "r2 : Nat"
expect length(euclidean_unique_thm.proof_steps) to be 8
expect euclidean_unique_thm.proof_steps[0].tactic to be "intro a b q1 r1 q2 r2 hb h1 h2"
expect contains(euclidean_unique_thm.proof_steps[3].tactic, "Nat.div_eq_of_lt_le") to be yes
expect contains(euclidean_unique_thm.proof_steps[5].tactic, "Nat.div_add_mod") to be yes
expect contains(euclidean_unique_thm.proof_steps[7].tactic, "hq1.trans hq2.symm") to be yes
set euclidean_unique_stmt to euclidean_unique_thm.statement
expect euclidean_unique_stmt.kind to be "forall"
expect euclidean_unique_stmt.param to be "a"
expect euclidean_unique_stmt.body.param to be "b"
expect euclidean_unique_stmt.body.body.param to be "q1"
expect euclidean_unique_stmt.body.body.body.param to be "r1"
expect euclidean_unique_stmt.body.body.body.body.param to be "q2"
expect euclidean_unique_stmt.body.body.body.body.body.param to be "r2"
set euclidean_unique_implication to euclidean_unique_stmt.body.body.body.body.body.body
expect euclidean_unique_implication.kind to be "implies"
expect euclidean_unique_implication.premise.kind to be "greater_than"
expect euclidean_unique_implication.premise.left.name to be "b"
expect euclidean_unique_implication.premise.right.name to be "0"
set euclidean_h1_implication to euclidean_unique_implication.conclusion
expect euclidean_h1_implication.kind to be "implies"
expect euclidean_h1_implication.premise.kind to be "and"
expect euclidean_h1_implication.premise.left.right.name to be "b * q1 + r1"
expect euclidean_h1_implication.premise.right.right.name to be "r1"
set euclidean_h2_implication to euclidean_h1_implication.conclusion
expect euclidean_h2_implication.kind to be "implies"
expect euclidean_h2_implication.premise.left.right.name to be "b * q2 + r2"
expect euclidean_h2_implication.premise.right.right.name to be "r2"
set euclidean_conclusion to euclidean_h2_implication.conclusion
expect euclidean_conclusion.kind to be "and"
expect euclidean_conclusion.left.left.name to be "q1"
expect euclidean_conclusion.left.right.name to be "q2"
expect euclidean_conclusion.right.left.name to be "r1"
expect euclidean_conclusion.right.right.name to be "r2"

expect contains(euclidean_trans, "for every natural number a") to be yes
expect contains(euclidean_trans, "for every natural number b") to be yes
expect contains(euclidean_trans, "if b is greater than 0") to be yes
expect contains(euclidean_trans, "there exists some natural number q") to be yes
expect contains(euclidean_trans, "there exists some natural number r") to be yes
expect contains(euclidean_trans, "a is equal to b * q + r") to be yes
expect contains(euclidean_trans, "b is greater than r") to be yes
set euclidean_unique_trans to rean.translate_theorem(euclidean_unique_thm)
expect contains(euclidean_unique_trans, "euclidean_division_unique") to be yes
expect contains(euclidean_unique_trans, "q1 is equal to q2") to be yes
expect contains(euclidean_unique_trans, "r1 is equal to r2") to be yes

set euclidean_audit to rean.audit(euclidean_thm)
expect euclidean_audit.sound to be yes
expect euclidean_audit.kernel_verified to be no
expect euclidean_audit.verification to be "structural"
expect contains(euclidean_audit.reason, "euclidean_division") to be yes
expect contains(euclidean_audit.reason, "structural") to be yes
set euclidean_unique_audit to rean.audit(euclidean_unique_thm)
expect euclidean_unique_audit.sound to be yes
expect contains(euclidean_unique_audit.reason, "euclidean_division_unique") to be yes

set euclidean_walk to rean.explain_proof(euclidean_thm)
expect contains(euclidean_walk, "intro a b hb") to be yes
expect contains(euclidean_walk, "a / b, a % b") to be yes
expect contains(euclidean_walk, "Nat.div_add_mod") to be yes
expect contains(euclidean_walk, "Nat.mod_lt") to be yes
expect contains(euclidean_walk, "Q.E.D.") to be yes
set euclidean_unique_walk to rean.explain_proof(euclidean_unique_thm)
expect contains(euclidean_unique_walk, "rcases h1") to be yes
expect contains(euclidean_unique_walk, "rcases h2") to be yes
expect contains(euclidean_unique_walk, "Nat.div_eq_of_lt_le") to be yes
expect contains(euclidean_unique_walk, "Nat.div_add_mod") to be yes
expect contains(euclidean_unique_walk, "Q.E.D.") to be yes

expect euclidean_roundtrip.ok to be yes
expect euclidean_roundtrip.ast.kind to be "forall"
expect contains(euclidean_roundtrip.reason, "preserved") to be yes
set euclidean_unique_roundtrip to euclidean_division.verify_uniqueness_roundtrip()
expect euclidean_unique_roundtrip.ok to be yes
expect euclidean_unique_roundtrip.ast.kind to be "forall"
expect rean.verify_roundtrip_ast(euclidean_division.get_statement()).ok to be yes
expect rean.verify_roundtrip_ast(euclidean_division.get_uniqueness_statement()).ok to be yes

set euclidean_lean_src to files_read("lean/euclidean_division.lean")
expect contains(euclidean_lean_src, "theorem euclidean_division_exists") to be yes
expect contains(euclidean_lean_src, "theorem euclidean_division_unique") to be yes
expect contains(euclidean_lean_src, "theorem euclidean_division_exists_unique") to be yes
expect contains(euclidean_lean_src, "theorem euclidean_division ") to be yes
expect contains(euclidean_lean_src, "Nat.div_add_mod") to be yes
expect contains(euclidean_lean_src, "Nat.mod_lt") to be yes
expect contains(euclidean_lean_src, "Nat.div_eq_of_lt_le") to be yes
expect contains(euclidean_lean_src, "#print axioms euclidean_division") to be yes
expect contains(euclidean_lean_src, "sorry") to be no
expect contains(euclidean_lean_src, "admit") to be no
expect contains(euclidean_lean_src, "sorryAx") to be no
expect contains(euclidean_lean_src, "native_decide") to be no
expect contains(euclidean_lean_src, "implemented_by") to be no
expect files_read("modules/EuclideanDivision.rb") to be files_read("theorems/euclidean_division.rb")


// Infinitude of Primes: statement, translation, proof, audit and roundtrip
say "[15b/15] Testing Euclid's infinitude of primes..."
set inf_thm to infinitude_primes.get_theorem()
expect inf_thm.name to be "infinitude_of_primes"
expect length(inf_thm.params) to be 1
expect inf_thm.params[0] to be "n : Nat"
set inf_stmt to inf_thm.statement
expect inf_stmt.kind to be "forall"
expect inf_stmt.param to be "n"
expect inf_stmt.type to be "Nat"
expect inf_stmt.body.kind to be "exists"
expect inf_stmt.body.param to be "p"
expect inf_stmt.body.type to be "Nat"
expect inf_stmt.body.body.kind to be "and"
expect inf_stmt.body.body.left.kind to be "greater_than"
expect inf_stmt.body.body.left.left.name to be "p"
expect inf_stmt.body.body.left.right.name to be "n"
expect inf_stmt.body.body.right.kind to be "predicate"
expect inf_stmt.body.body.right.name to be "Prime"
expect inf_stmt.body.body.right.args[0].name to be "p"
set inf_candidate to infinitude_primes.get_factorial_candidate()
expect inf_candidate.kind to be "var"
expect inf_candidate.name to be "fact n + 1"
expect infinitude_primes.get_candidate().name to be "fact n + 1"
set inf_bound to infinitude_primes.get_prime_exceeds_n()
expect inf_bound.kind to be "greater_than"
expect inf_bound.left.name to be "p"
expect inf_bound.right.name to be "n"
set inf_imports to infinitude_primes.get_imports()
expect is_list(inf_imports) to be yes
expect length(inf_imports) to be 4
expect inf_imports[0] to be "Init"
expect inf_imports[1] to be "Init.Data.Nat.Lemmas"
expect inf_imports[2] to be "Init.Data.Nat.Dvd"
expect inf_imports[3] to be "Init.Omega"
expect length(inf_thm.imports) to be 4
set inf_deps to infinitude_primes.get_dependencies()
expect length(inf_deps) to be 4
expect inf_deps[0] to be "Nat.Prime"
expect inf_deps[1] to be "Nat.strongRecOn"
expect inf_deps[2] to be "Nat.dvd_sub"
expect inf_deps[3] to be "Nat.dvd_one"
set inf_alt_thm to infinitude_primes.get_theorem_prime_first()
expect rean.audit(inf_alt_thm).sound to be yes
expect inf_alt_thm.statement.body.body.left.kind to be "predicate"
set inf_trans to rean.translate_theorem(inf_thm)
say "  Translation: " + inf_trans
expect contains(inf_trans, "infinitude_of_primes") to be yes
expect contains(inf_trans, "for every natural number n") to be yes
expect contains(inf_trans, "there exists some natural number p") to be yes
expect contains(inf_trans, "p is greater than n") to be yes
expect contains(inf_trans, "p is a prime number") to be yes
set inf_walk to rean.explain_proof(inf_thm)
say inf_walk
expect contains(inf_walk, "intro n") to be yes
expect contains(inf_walk, "fact n + 1") to be yes
expect contains(inf_walk, "exists_prime_dvd") to be yes
expect contains(inf_walk, "Nat.le_of_not_lt") to be yes
expect contains(inf_walk, "hppos : 0 < p") to be yes
expect contains(inf_walk, "dvd_fact hppos hpn") to be yes
expect contains(inf_walk, "Nat.dvd_sub") to be yes
expect contains(inf_walk, "Nat.dvd_one") to be yes
expect contains(inf_walk, "Q.E.D.") to be yes
set inf_audit to rean.audit(inf_thm)
expect inf_audit.sound to be yes
expect inf_audit.kernel_verified to be no
expect inf_audit.verification to be "structural"
expect contains(inf_audit.reason, "infinitude_of_primes") to be yes
expect contains(inf_audit.reason, "structural") to be yes
set inf_roundtrip to infinitude_primes.verify_roundtrip()
expect inf_roundtrip.ok to be yes
expect inf_roundtrip.ast.kind to be "forall"
expect inf_roundtrip.ast.param to be "n"
expect infinitude_primes.verify_canonical_roundtrip().ok to be yes
set inf_before_text to rean.serialize_ast(inf_stmt)
set inf_restored to rean.deserialize_ast(inf_before_text)
expect rean.serialize_ast(inf_restored) to be inf_before_text
expect inf_restored.body.body.left.kind to be "greater_than"
expect inf_restored.body.body.right.name to be "Prime"
expect rean.verify_roundtrip_ast(inf_stmt).ok to be yes
set inf_lean_src to files_read("lean/infinitude_of_primes.lean")
expect contains(inf_lean_src, "def Prime") to be yes
expect contains(inf_lean_src, "def fact") to be yes
expect contains(inf_lean_src, "theorem fact_pos") to be yes
expect contains(inf_lean_src, "theorem dvd_fact") to be yes
expect contains(inf_lean_src, "theorem exists_prime_dvd") to be yes
expect contains(inf_lean_src, "theorem infinitude_of_primes") to be yes
expect contains(inf_lean_src, "∀ n : Nat, ∃ p : Nat, n < p ∧ Nat.Prime p") to be yes
expect contains(inf_lean_src, "Nat.strongRecOn") to be yes
expect contains(inf_lean_src, "Nat.dvd_sub") to be yes
expect contains(inf_lean_src, "import Lean.Elab.Command") to be yes
expect contains(inf_lean_src, "#print axioms infinitude_of_primes") to be yes
expect contains(inf_lean_src, "Lean.collectAxioms") to be yes
expect contains(inf_lean_src, "unexpected axioms") to be yes
expect contains(inf_lean_src, "``InfinitudeOfPrimes.infinitude_of_primes") to be yes
expect contains(inf_lean_src, "``InfinitudeOfPrimes.exists_prime_dvd") to be yes
expect contains(inf_lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
expect contains(inf_lean_src, "fact 5 = 120") to be yes
expect contains(inf_lean_src, "sorry") to be no
expect contains(inf_lean_src, "admit") to be no
expect contains(inf_lean_src, "sorryAx") to be no
expect contains(inf_lean_src, "native_decide") to be no
expect contains(inf_lean_src, "implemented_by") to be no
expect contains(inf_lean_src, "ofReduceBool") to be no
expect contains(inf_lean_src, "axiom ") to be no
expect contains(inf_lean_src, "constant ") to be no
expect contains(inf_lean_src, "opaque ") to be no
expect contains(inf_lean_src, "unsafe ") to be no
expect contains(inf_lean_src, "extern ") to be no

// Infinitude adversarial hardening: nil/primitive/malformed/oversized/deep AST,
// forbidden trust escapes, unicode evasion, binder drift, and display limits.
expect infinitude_primes._roundtrip(nothing).ok to be no
expect contains(infinitude_primes._roundtrip(nothing).reason, "empty") to be yes
expect infinitude_primes._roundtrip(5).ok to be no
expect infinitude_primes._roundtrip([]).ok to be no
set inf_missing_body to infinitude_primes._roundtrip({ kind: "forall", param: "n", type: "Nat" })
expect inf_missing_body.ok to be no
expect contains(inf_missing_body.reason, "validation") to be yes
set inf_wrong_arity to infinitude_primes._roundtrip({ kind: "exists", param: "p", type: "Nat", body: { kind: "predicate", name: "Prime", args: [{ kind: "var", name: "p" }, { kind: "var", name: "n" }] } })
expect inf_wrong_arity.ok to be no
expect contains(inf_wrong_arity.reason, "requires exactly 1") to be yes
set inf_unsafe_binder to infinitude_primes._roundtrip({ kind: "forall", param: "../../etc/passwd", type: "Nat", body: { kind: "var", name: "n" } })
expect inf_unsafe_binder.ok to be no
expect contains(inf_unsafe_binder.reason, "not a valid identifier") to be yes
set inf_oversized_name to ""
set inf_oversized_i to 0
while inf_oversized_i < 5000
    set inf_oversized_name to inf_oversized_name + "x"
    set inf_oversized_i to inf_oversized_i + 1
end
set inf_oversized to infinitude_primes._roundtrip({ kind: "var", name: inf_oversized_name })
expect inf_oversized.ok to be no
expect contains(inf_oversized.reason, "maximum length") to be yes
set inf_deep to { kind: "var", name: "n" }
set inf_deep_i to 0
while inf_deep_i < 300
    set inf_deep to { kind: "forall", param: "n", type: "Nat", body: inf_deep }
    set inf_deep_i to inf_deep_i + 1
end
expect contains(infinitude_primes._roundtrip(inf_deep).reason, "depth") to be yes
set inf_escapes to ["sorry", "admit", "sorryAx", "native_decide", "ofReduceBool", "implemented_by", "axiom", "constant", "opaque", "unsafe", "extern"]
set inf_escape_index to 0
while inf_escape_index < length(inf_escapes)
    set inf_escaped_thm to { kind: "theorem", name: "infinitude_of_primes", params: inf_thm.params, statement: inf_thm.statement, proof_steps: [ { kind: "tactic_step", tactic: inf_escapes[inf_escape_index], explanation: "pretend" } ] }
    expect rean.audit(inf_escaped_thm).sound to be no
    expect contains(rean.audit(inf_escaped_thm).reason, "forbidden trust escape") to be yes
    set inf_escape_index to inf_escape_index + 1
end
set inf_unicode_sorry to { kind: "theorem", name: "infinitude_of_primes", params: inf_thm.params, statement: inf_thm.statement, proof_steps: [ { kind: "tactic_step", tactic: "sorr\u200By", explanation: "pretend" } ] }
expect rean.audit(inf_unicode_sorry).sound to be no
expect contains(rean.audit(inf_unicode_sorry).reason, "forbidden trust escape") to be yes
set inf_drift_stmt to { kind: "forall", param: "n", type: "Bool", body: inf_stmt.body }
set inf_drift_thm to { kind: "theorem", name: "infinitude_of_primes", params: ["n : Nat"], statement: inf_drift_stmt, proof_steps: [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix n." } ] }
expect rean.audit(inf_drift_thm).sound to be no
expect contains(rean.audit(inf_drift_thm).reason, "type") to be yes
set inf_many_steps to []
set inf_many_i to 0
while inf_many_i < 2049
    set inf_many_steps to push(inf_many_steps, { kind: "tactic_step", tactic: "omega", explanation: "close the branch" })
    set inf_many_i to inf_many_i + 1
end
set inf_many_thm to { kind: "theorem", name: "infinitude_of_primes", params: inf_thm.params, statement: inf_thm.statement, proof_steps: inf_many_steps }
expect rean.audit(inf_many_thm).sound to be no
expect contains(rean.audit(inf_many_thm).reason, "maximum step count") to be yes
expect rean.audit(nothing).sound to be no
expect rean.translate_theorem(nothing) to be "Theorem: unavailable"
expect rean.explain_proof(nothing) to be "Proof Walkthrough: unavailable"
set inf_huge_thm to { kind: "theorem", name: inf_oversized_name, params: inf_thm.params, statement: inf_thm.statement, proof_steps: inf_thm.proof_steps }
expect contains(rean.translate_theorem(inf_huge_thm), "<oversized theorem name>") to be yes
expect contains(rean.explain_proof(inf_huge_thm), "<oversized theorem name>") to be yes
set inf_html_thm to { kind: "theorem", name: "infinitude_of_primes", params: inf_thm.params, statement: inf_thm.statement, proof_steps: [ { kind: "tactic_step", tactic: "exact <script>alert(1)</script>", explanation: "<img src=x onerror=alert(1)>" }, { kind: "tactic_step", tactic: "have h : 0 < n", explanation: "Keep the ordinary comparison readable." } ] }
set inf_html_walk to rean.explain_proof(inf_html_thm)
expect contains(inf_html_walk, "<script") to be no
expect contains(inf_html_walk, "<img") to be no
expect contains(inf_html_walk, "0 < n") to be yes
expect files_read("modules/InfinitudeOfPrimes.rb") to be files_read("theorems/infinitude_of_primes.rb")

// Mobius Inversion Formula (rean-029): divisors, Dirichlet convolution,
// the Mobius divisor-sum indicator, and the inversion theorem.
say "[mobius] Testing Mobius inversion utilities and theorem..."
set mi_divs to mobius.divisors(12)
expect length(mi_divs) to be 6
expect mi_divs[0] to be 1
expect mi_divs[1] to be 2
expect mi_divs[2] to be 3
expect mi_divs[3] to be 4
expect mi_divs[4] to be 6
expect mi_divs[5] to be 12
set mi_proper to mobius.proper_divisors(12)
expect length(mi_proper) to be 5
expect mi_proper[4] to be 6

// Lean boundary convention: divisors 0 = [0] and properDivisors 0 = [].
set mi_zero_divs to mobius.divisors(0)
expect length(mi_zero_divs) to be 1
expect mi_zero_divs[0] to be 0
expect length(mobius.proper_divisors(0)) to be 0
set mi_one_divs to mobius.divisors(1)
expect length(mi_one_divs) to be 1
expect mi_one_divs[0] to be 1
expect length(mobius.proper_divisors(1)) to be 0

set mi_mu to mobius.mobius_table(12)
expect length(mi_mu) to be 13
expect mi_mu[0] to be 0
expect mi_mu[1] to be 1
expect mi_mu[2] to be -1
expect mi_mu[3] to be -1
expect mi_mu[4] to be 0
expect mi_mu[6] to be 1
expect mi_mu[12] to be 0
expect mobius.mobius_value(0) to be 0
expect mobius.mobius_value(7) to be -1
expect mobius.mobius_value(30) to be -1

expect mobius.sum_mobius_divisors(0) to be 0
expect mobius.sum_mobius_divisors(1) to be 1
expect mobius.sum_mobius_divisors(2) to be 0
expect mobius.sum_mobius_divisors(6) to be 0
expect mobius.sum_mobius_divisors(12) to be 0
set mi_n to 1
while mi_n <= 12
    if mi_n is 1 then
        expect mobius.sum_mobius_divisors(mi_n) to be 1
    end
    if mi_n is not 1 then
        expect mobius.sum_mobius_divisors(mi_n) to be 0
    end
    set mi_n to mi_n + 1
end

set mi_zeta to mobius.zeta_table(12)
set mi_n to 1
while mi_n <= 12
    expect mobius.dirichlet_convolution(mi_mu, mi_zeta, mi_n) to be mobius.epsilon_value(mi_n)
    set mi_n to mi_n + 1
end
expect mobius.dirichlet_convolution(mi_mu, mi_zeta, 1) to be 1
expect mobius.dirichlet_convolution(mi_mu, mi_zeta, 6) to be 0
expect mobius.dirichlet_convolution(mi_mu, mi_zeta, 12) to be 0

set mi_f to [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
set mi_g to mobius.divisor_transform_table(mi_f, 12)
expect mi_g[0] to be 5
expect mi_g[1] to be 1
expect mi_g[2] to be 3
expect mi_g[6] to be 12
expect mi_g[12] to be 28
set mi_recovered to mobius.inverse_divisor_transform(mi_f, 12)
expect mi_recovered[0] to be 5
set mi_i to 1
while mi_i < length(mi_f)
    expect mi_recovered[mi_i] to be mi_f[mi_i]
    set mi_i to mi_i + 1
end
set mi_small to mobius.inverse_divisor_transform([5, 5, 5], 2)
expect length(mi_small) to be 3
expect mi_small[0] to be 5
expect mi_small[1] to be 5
expect mi_small[2] to be 5

// Malformed and oversized inputs must return structured errors, not crash.
set mi_text_divisors to mobius.divisors("12")
expect mi_text_divisors.ok to be no
expect contains(mi_text_divisors.error, "nonnegative integer") to be yes
set mi_nil_divisors to mobius.divisors(nothing)
expect mi_nil_divisors.ok to be no
expect contains(mi_nil_divisors.error, "nonnegative integer") to be yes
set mi_fractional_divisors to mobius.divisors(3.5)
expect mi_fractional_divisors.ok to be no
expect contains(mi_fractional_divisors.error, "nonnegative integer") to be yes
set mi_text_table to mobius.mobius_table("5")
expect mi_text_table.ok to be no
expect contains(mi_text_table.error, "nonnegative integer") to be yes
set mi_fractional_value to mobius.mobius_value(3.5)
expect mi_fractional_value.ok to be no
expect contains(mi_fractional_value.error, "nonnegative integer") to be yes
set mi_bad_lookup to mobius._lookup([1, 2], 3.5)
expect mi_bad_lookup.ok to be no
expect contains(mi_bad_lookup.error, "nonnegative integer") to be yes
set mi_nil_lookup to mobius._lookup(nothing, 0)
expect mi_nil_lookup.ok to be no
expect contains(mi_nil_lookup.error, "list") to be yes
set mi_oversized_table to mobius.mobius_table(1000000)
expect mi_oversized_table.ok to be no
expect contains(mi_oversized_table.error, "no larger than") to be yes
set mi_oversized_divisors to mobius.divisors(10001)
expect mi_oversized_divisors.ok to be no
expect contains(mi_oversized_divisors.error, "no larger than") to be yes
set mi_short_sum to mobius.divisor_sum([1, 2], 5)
expect mi_short_sum.ok to be no
expect contains(mi_short_sum.error, "requires a value") to be yes
set mi_short_conv to mobius.dirichlet_convolution([1], [1], 2)
expect mi_short_conv.ok to be no
expect contains(mi_short_conv.error, "requires") to be yes

set mi_thm to mobius.get_theorem()
expect mi_thm.name to be "mobius_inversion"
expect mi_thm.params[0] to be "f : Nat → Int"
expect mi_thm.params[1] to be "g : Nat → Int"
expect mi_thm.params[2] to be "h : ∀ n, 0 < n → g n = divisorSum f n"
expect mi_thm.statement.kind to be "forall"
expect mi_thm.statement.param to be "f"
expect mi_thm.statement.type to be "Function Nat Int"
set mi_forall_g to mi_thm.statement.body
expect mi_forall_g.kind to be "forall"
expect mi_forall_g.param to be "g"
expect mi_forall_g.type to be "Function Nat Int"
set mi_hypothesis_implication to mi_forall_g.body
expect mi_hypothesis_implication.kind to be "implies"
set mi_hypothesis to mi_hypothesis_implication.premise
expect mi_hypothesis.kind to be "forall"
expect mi_hypothesis.param to be "n"
expect mi_hypothesis.type to be "Nat"
expect mi_hypothesis.body.kind to be "implies"
expect mi_hypothesis.body.premise.kind to be "greater_than"
expect mi_hypothesis.body.premise.left.name to be "n"
expect mi_hypothesis.body.premise.right.name to be "0"
set mi_transform to mi_hypothesis.body.conclusion
expect mi_transform.kind to be "equals"
expect mi_transform.left.kind to be "app"
expect mi_transform.left.fn.name to be "g"
expect mi_transform.left.arg.name to be "n"
expect mi_transform.right.kind to be "divisor_sum"
expect mi_transform.right.binder to be "d"
expect mi_transform.right.domain.fn.name to be "Nat.divisors"
expect mi_transform.right.body.kind to be "app"
expect mi_transform.right.body.fn.name to be "f"
expect mi_transform.right.body.arg.name to be "d"
set mi_forall_n to mi_hypothesis_implication.conclusion
expect mi_forall_n.kind to be "forall"
expect mi_forall_n.param to be "n"
expect mi_forall_n.type to be "Nat"
expect mi_forall_n.body.kind to be "implies"
expect mi_forall_n.body.premise.kind to be "greater_than"
set mi_inversion to mi_forall_n.body.conclusion
expect mi_inversion.kind to be "equals"
expect mi_inversion.left.kind to be "app"
expect mi_inversion.left.fn.name to be "f"
expect mi_inversion.left.arg.name to be "n"
expect mi_inversion.right.kind to be "divisor_sum"
expect mi_inversion.right.binder to be "d"
expect mi_inversion.right.domain.fn.name to be "Nat.divisors"
expect mi_inversion.right.body.kind to be "mul"
expect mi_inversion.right.body.left.kind to be "app"
expect mi_inversion.right.body.left.fn.name to be "mobius"
expect mi_inversion.right.body.left.arg.name to be "d"
expect mi_inversion.right.body.right.kind to be "app"
expect mi_inversion.right.body.right.fn.name to be "g"
expect mi_inversion.right.body.right.arg.kind to be "floor_div"
expect mi_inversion.right.body.right.arg.numerator.name to be "n"
expect mi_inversion.right.body.right.arg.denominator.name to be "d"

set mi_translation to rean.translate_theorem(mi_thm)
expect mi_translation to be "Theorem 'mobius_inversion': for every integer-valued sequence f, for every integer-valued sequence g, if for every natural number n, if n is greater than 0, then g applied to n is equal to the sum over d in the positive divisors of n of f applied to d holds, then for every natural number n, if n is greater than 0, then f applied to n is equal to the sum over d in the positive divisors of n of mobius applied to d multiplied by g applied to the floor of n divided by d holds"

set mi_audit to rean.audit(mi_thm)
expect mi_audit.sound to be yes
expect mi_audit.kernel_verified to be no
expect mi_audit.verification to be "structural"
expect contains(mi_audit.reason, "mobius_inversion") to be yes
expect contains(mi_audit.reason, "structural") to be yes

set mi_lemmas to mobius.get_lemmas()
expect length(mi_lemmas) to be 2
set mi_sum_lemma to mobius.get_mobius_sum_lemma()
expect mi_sum_lemma.kind to be "equals"
expect mi_sum_lemma.left.kind to be "divisor_sum"
expect mi_sum_lemma.left.body.name to be "mu d"
expect mi_sum_lemma.right.name to be "if n = 1 then 1 else 0"
set mi_conv_lemma to mobius.get_convolution_identity()
expect mi_conv_lemma.left.kind to be "divisor_sum"
expect contains(rean.translate(mi_conv_lemma), "mu d * 1") to be yes
set mi_convolution to mobius.get_dirichlet_convolution()
expect mi_convolution.kind to be "divisor_sum"
expect mi_convolution.body.kind to be "mul"
expect mi_convolution.body.left.fn.name to be "f"
expect mi_convolution.body.right.fn.name to be "g"
set mi_mobius_convolution to mobius.get_mobius_convolution()
expect mi_mobius_convolution.kind to be "divisor_sum"
expect mi_mobius_convolution.body.kind to be "mul"
expect mi_mobius_convolution.body.left.fn.name to be "mobius"
expect mi_mobius_convolution.body.right.fn.name to be "g"

set mi_before_text to rean.serialize_ast(mi_thm.statement)
set mi_restored to rean.deserialize_ast(mi_before_text)
expect rean.serialize_ast(mi_restored) to be mi_before_text
expect mi_restored.kind to be "forall"
expect mi_restored.body.kind to be "forall"
expect mi_restored.body.body.kind to be "implies"
expect mi_restored.body.body.premise.kind to be "forall"
expect mi_restored.body.body.conclusion.kind to be "forall"
expect mi_restored.body.body.conclusion.body.conclusion.kind to be "equals"
expect mi_restored.body.body.conclusion.body.conclusion.right.kind to be "divisor_sum"
set mi_roundtrip to rean.verify_roundtrip_ast(mi_thm.statement)
expect mi_roundtrip.ok to be yes
expect contains(mi_roundtrip.reason, "preserved") to be yes
set mi_module_roundtrip to mobius.verify_roundtrip()
expect mi_module_roundtrip.ok to be yes
expect mi_module_roundtrip.ast.kind to be "forall"

set mi_lean_src to files_read("lean/mobius_inversion.lean")
expect contains(mi_lean_src, "noncomputable def mobius") to be yes
expect contains(mi_lean_src, "def dirichlet") to be yes
expect contains(mi_lean_src, "theorem sum_mobius_divisors") to be yes
expect contains(mi_lean_src, "theorem mobius_inversion") to be yes
expect contains(mi_lean_src, "theorem mobius_inversion (f g : Nat → Int)") to be yes
expect contains(mi_lean_src, "(h : ∀ n, 0 < n → g n = divisorSum f n)") to be yes
expect contains(mi_lean_src, "∀ n, 0 < n → f n = dirichlet mobius g n") to be yes
expect contains(mi_lean_src, "pair_sum_swap") to be yes
expect contains(mi_lean_src, "#print axioms mobius_inversion") to be yes
expect contains(mi_lean_src, "Lean.collectAxioms") to be yes
expect contains(mi_lean_src, "run_cmd do") to be yes
expect contains(mi_lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
expect contains(mi_lean_src, "unexpected axioms") to be yes
expect contains(mi_lean_src, "divisorSum mobius 1 = 1") to be yes
expect contains(mi_lean_src, "divisorSum mobius 2 = 0") to be yes
expect contains(mi_lean_src, "divisorSum mobius 6 = 0") to be yes
expect contains(mi_lean_src, "divisorSum mobius 12 = 0") to be yes
expect contains(mi_lean_src, "sorry") to be no
expect contains(mi_lean_src, "admit") to be no
expect contains(mi_lean_src, "sorryAx") to be no
expect contains(mi_lean_src, "axiom ") to be no
expect contains(mi_lean_src, "unsafe ") to be no
expect contains(mi_lean_src, "native_decide") to be no
expect contains(mi_lean_src, "@[implemented_by") to be no
expect contains(mi_lean_src, "extern ") to be no
set mi_toolchain to files_read("lean-toolchain")
expect contains(mi_toolchain, "leanprover/lean4:v4.36.0") to be yes
set mi_manifest to files_read("rb.toml")
expect contains(mi_manifest, "target_version = \"4.36.0\"") to be yes
expect files_read("modules/MobiusInversion.rbl") to be files_read("theorems/mobius_inversion.rbl")

say "=== All Rean Structural Tests Passed (Lean kernel verification is performed by the external gate) ==="
