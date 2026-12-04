// Tests for Soundness Auditor & Verifier

test "auditor verifies valid canonical theorem"
    import Rean as rean
    import EuclidPrimes as euclid

    set thm to euclid.get_theorem()
    set report to rean.audit(thm)

    expect report.sound to be yes
end

test "auditor rejects empty proof conjecture"
    import Rean as rean

    set bad_thm to {
        kind: "theorem",
        name: "unproven_conjecture",
        params: [],
        statement: rean.make_var("p"),
        proof_steps: []
    }
    set report to rean.audit(bad_thm)

    expect report.sound to be no
end
