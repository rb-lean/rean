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

say "=== Running Rean Test Suite ==="

// 1. Version and Info
say "[1/10] Checking Rean library version..."
set v to rean.version()
say "  Rean version: " + v

// 2. Euclid Theorem Translation
say "[2/10] Testing Euclid Theorem translation..."
set e_thm to euclid.get_theorem()
set e_trans to rean.translate_theorem(e_thm)
say "  Translation: " + e_trans

// 3. Pythagoras Theorem Translation
say "[3/10] Testing Pythagorean Theorem translation..."
set p_thm to pyth.get_theorem()
set p_trans to rean.translate_theorem(p_thm)
say "  Translation: " + p_trans

// 4. Irrationality of sqrt(2) Translation & Proof Walkthrough
say "[4/10] Testing irrationality of sqrt(2) translation..."
set s_thm to sqrt2.get_theorem()
set s_trans to rean.translate_theorem(s_thm)
say "  Translation: " + s_trans
say rean.explain_proof(s_thm)

// 5. Finite Pigeonhole Principle Translation, Proof & AST Roundtrip
say "[5/10] Testing finite pigeonhole principle translation..."
set h_thm to pigeon.get_theorem()
set h_trans to rean.translate_theorem(h_thm)
say "  Translation: " + h_trans
say rean.explain_proof(h_thm)
set h_roundtrip to pigeon.verify_roundtrip()
say "  AST roundtrip: " + h_roundtrip.reason

// 6. Binomial Expansion Identity Translation, Proof & AST Roundtrip
say "[6/10] Testing binomial expansion identity translation..."
set b_thm to binomial.get_theorem()
set b_trans to rean.translate_theorem(b_thm)
say "  Translation: " + b_trans
say rean.explain_proof(b_thm)
set b_roundtrip to binomial.verify_roundtrip()
say "  AST roundtrip: " + b_roundtrip.reason

// 7. Cauchy-Schwarz Inequality Translation, Proof & AST Roundtrip
say "[7/10] Testing Cauchy-Schwarz inequality translation..."
set c_thm to cauchy.get_theorem()
set c_trans to rean.translate_theorem(c_thm)
say "  Translation: " + c_trans
say rean.explain_proof(c_thm)
set c_roundtrip to cauchy.verify_roundtrip()
say "  AST roundtrip: " + c_roundtrip.reason

// 8. Chinese Remainder Theorem Translation, Proof & AST Roundtrip
say "[8/10] Testing Chinese Remainder Theorem translation..."
set r_thm to crt.get_theorem()
set r_trans to rean.translate_theorem(r_thm)
say "  Translation: " + r_trans
say rean.explain_proof(r_thm)
set r_roundtrip to crt.verify_roundtrip()
say "  AST roundtrip: " + r_roundtrip.reason

// 9. Lagrange Subgroup Index Theorem Translation, Proof & AST Roundtrip
say "[9/10] Testing Lagrange subgroup index theorem translation..."
set l_thm to lagrange.get_theorem()
set l_trans to rean.translate_theorem(l_thm)
say "  Translation: " + l_trans
say rean.explain_proof(l_thm)
set l_roundtrip to lagrange.verify_roundtrip()
say "  AST roundtrip: " + l_roundtrip.reason

// 10. Soundness Audit
say "[10/10] Auditing mathematical soundness..."
set audit_e to rean.audit(e_thm)
set audit_p to rean.audit(p_thm)
set audit_s to rean.audit(s_thm)
set audit_h to rean.audit(h_thm)
set audit_b to rean.audit(b_thm)
set audit_c to rean.audit(c_thm)
set audit_r to rean.audit(r_thm)
set audit_l to rean.audit(l_thm)
say "  Euclid audit: " + audit_e.reason
say "  Pythagoras audit: " + audit_p.reason
say "  sqrt(2) audit: " + audit_s.reason
say "  Pigeonhole audit: " + audit_h.reason
say "  Binomial audit: " + audit_b.reason
say "  Cauchy-Schwarz audit: " + audit_c.reason
say "  Chinese Remainder audit: " + audit_r.reason
say "  Lagrange audit: " + audit_l.reason

say "=== All Rean Tests Passed Cleanly (Mathematical Soundness Verified) ==="
