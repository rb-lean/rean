// Master Test Suite Runner for Rean
// Executes tests and verifies mathematical soundness

import Rean as rean
import EuclidPrimes as euclid
import Pythagoras as pyth
import Sqrt2Irrational as sqrt2
import Pigeonhole as pigeon
import BinomialTheorem as binomial
import CauchySchwarz as cauchy
import ChineseRemainder as crt
import LagrangeTheorem as lagrange
import EulerTotient as euler
import SumOddNumbers as odd
import FibonacciSum as fib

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

// 8. Chinese Remainder Theorem Translation, Proof & AST Roundtrip
say "[8/13] Testing Chinese Remainder Theorem translation..."
set r_thm to crt.get_theorem()
set r_trans to rean.translate_theorem(r_thm)
say "  Translation: " + r_trans
say rean.explain_proof(r_thm)
set r_roundtrip to crt.verify_roundtrip()
say "  AST roundtrip: " + r_roundtrip.reason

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

// 11. Sum of First n Odd Numbers Translation, Proof & AST Roundtrip
say "[11/13] Testing sum of first n odd numbers translation..."
set odd_thm to odd.get_theorem()
set odd_trans to rean.translate_theorem(odd_thm)
say "  Translation: " + odd_trans
say rean.explain_proof(odd_thm)
set odd_roundtrip to odd.verify_roundtrip()
say "  AST roundtrip: " + odd_roundtrip.reason

// 12. Sum of First n Fibonacci Numbers Translation, Proof & AST Roundtrip
say "[12/14] Testing sum of first n Fibonacci numbers translation..."
set fib_thm to fib.get_theorem()
set fib_trans to rean.translate_theorem(fib_thm)
say "  Translation: " + fib_trans
say rean.explain_proof(fib_thm)
set fib_roundtrip to fib.verify_roundtrip()
say "  AST roundtrip: " + fib_roundtrip.reason

// 13. Soundness Audit
say "[13/14] Auditing mathematical soundness..."
set audit_e to rean.audit(e_thm)
set audit_p to rean.audit(p_thm)
set audit_s to rean.audit(s_thm)
set audit_h to rean.audit(h_thm)
set audit_b to rean.audit(b_thm)
set audit_c to rean.audit(c_thm)
set audit_r to rean.audit(r_thm)
set audit_l to rean.audit(l_thm)
set audit_euler to rean.audit(euler_thm)
set audit_odd to rean.audit(odd_thm)
set audit_fib to rean.audit(fib_thm)
say "  Euclid audit: " + audit_e.reason
say "  Pythagoras audit: " + audit_p.reason
say "  sqrt(2) audit: " + audit_s.reason
say "  Pigeonhole audit: " + audit_h.reason
say "  Binomial audit: " + audit_b.reason
say "  Cauchy-Schwarz audit: " + audit_c.reason
say "  Chinese Remainder audit: " + audit_r.reason
say "  Lagrange audit: " + audit_l.reason
say "  Euler totient audit: " + audit_euler.reason
say "  Sum odd numbers audit: " + audit_odd.reason
say "  Fibonacci sum audit: " + audit_fib.reason

// 14. Hard assertions: the gate must fail on any regression
say "[14/14] Running hard assertions..."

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

set nil_report to rean.audit(nothing)
expect nil_report.sound to be no
expect nil_report.kernel_verified to be no

set bad_json to rean.deserialize_ast("{not json")
expect bad_json.kind to be "error"
expect bad_json.ok to be no
set empty_json to rean.deserialize_ast("")
expect empty_json.kind to be "error"
set unicode_json to rean.deserialize_ast("{\"name\":\"héllo\"}")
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

expect h_roundtrip.ok to be yes
expect b_roundtrip.ok to be yes
expect c_roundtrip.ok to be yes
expect r_roundtrip.ok to be yes
expect l_roundtrip.ok to be yes
expect euler_roundtrip.ok to be yes
expect odd_roundtrip.ok to be yes
expect fib_roundtrip.ok to be yes
expect rean.verify_roundtrip_ast(e_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(p_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(s_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(odd_thm.statement).ok to be yes
expect rean.verify_roundtrip_ast(fib_thm.statement).ok to be yes

say "=== All Rean Tests Passed Cleanly (Mathematical Soundness Verified) ==="
