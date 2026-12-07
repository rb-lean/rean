// Tests for the Irrationality of sqrt(2) theorem component

test "sqrt2 theorem matches the Mathlib formal statement"
    import Sqrt2Irrational as sqrt2

    set thm to sqrt2.get_theorem()
    expect thm.name to be "irrational_sqrt_two"
    expect thm.statement.kind to be "predicate"
    expect thm.statement.name to be "Irrational"
    expect thm.statement.target to be "Real.sqrt 2"
end

test "sqrt2 theorem translates to plain english"
    import Rean as rean
    import Sqrt2Irrational as sqrt2

    set thm to sqrt2.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'irrational_sqrt_two': Real.sqrt 2 is an irrational number"
end

test "sqrt2 theorem passes the soundness audit"
    import Rean as rean
    import Sqrt2Irrational as sqrt2

    set report to rean.audit(sqrt2.get_theorem())

    expect report.sound to be yes
    expect contains(report.reason, "irrational_sqrt_two") to be yes
    expect report.kernel_verified to be no
    expect contains(report.reason, "structural") to be yes
end

test "sqrt2 proof walkthrough mirrors the Mathlib reduction"
    import Rean as rean
    import Sqrt2Irrational as sqrt2

    set walk to rean.explain_proof(sqrt2.get_theorem())

    expect contains(walk, "simpa using Nat.prime_two.irrational_sqrt") to be yes
    expect contains(walk, "Nat.Prime.irrational_sqrt") to be yes
    expect contains(walk, "Nat.prime_two") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end
