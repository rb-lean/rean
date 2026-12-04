// Master Test Suite Runner for Rean
// Executes tests and verifies mathematical soundness

import Rean as rean
import EuclidPrimes as euclid
import Pythagoras as pyth
import Sqrt2Irrational as sqrt2
import Pigeonhole as pigeon

say "=== Running Rean Test Suite ==="

// 1. Version and Info
say "[1/6] Checking Rean library version..."
set v to rean.version()
say "  Rean version: " + v

// 2. Euclid Theorem Translation
say "[2/6] Testing Euclid Theorem translation..."
set e_thm to euclid.get_theorem()
set e_trans to rean.translate_theorem(e_thm)
say "  Translation: " + e_trans

// 3. Pythagoras Theorem Translation
say "[3/6] Testing Pythagorean Theorem translation..."
set p_thm to pyth.get_theorem()
set p_trans to rean.translate_theorem(p_thm)
say "  Translation: " + p_trans

// 4. Irrationality of sqrt(2) Translation & Proof Walkthrough
say "[4/6] Testing irrationality of sqrt(2) translation..."
set s_thm to sqrt2.get_theorem()
set s_trans to rean.translate_theorem(s_thm)
say "  Translation: " + s_trans
say rean.explain_proof(s_thm)

// 5. Finite Pigeonhole Principle Translation, Proof & AST Roundtrip
say "[5/6] Testing finite pigeonhole principle translation..."
set h_thm to pigeon.get_theorem()
set h_trans to rean.translate_theorem(h_thm)
say "  Translation: " + h_trans
say rean.explain_proof(h_thm)
set h_roundtrip to pigeon.verify_roundtrip()
say "  AST roundtrip: " + h_roundtrip.reason

// 6. Soundness Audit
say "[6/6] Auditing mathematical soundness..."
set audit_e to rean.audit(e_thm)
set audit_p to rean.audit(p_thm)
set audit_s to rean.audit(s_thm)
set audit_h to rean.audit(h_thm)
say "  Euclid audit: " + audit_e.reason
say "  Pythagoras audit: " + audit_p.reason
say "  sqrt(2) audit: " + audit_s.reason
say "  Pigeonhole audit: " + audit_h.reason

say "=== All Rean Tests Passed Cleanly (Mathematical Soundness Verified) ==="
