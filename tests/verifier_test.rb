// Tests for Soundness Auditor & Verifier
import "src/lib.rb" as rean
import "theorems/euclid_primes.rb" as euclid

test "auditor verifies valid canonical theorem"
    set thm to euclid.get_theorem()
    set report to rean.audit(thm)
    
    expect report.sound to be true
end

test "auditor rejects empty proof conjecture"
    set bad_thm to {
        kind: "theorem",
        name: "unproven_conjecture",
        params: [],
        statement: rean.make_var("p"),
        proof_steps: []
    }
    set report to rean.audit(bad_thm)
    
    expect report.sound to be false
end
