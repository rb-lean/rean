// Tests for the GCD of Fibonacci Numbers component

test "gcd fibonacci theorem mirrors the Lean statement"
    import GcdFibonacci as gf

    set thm to gf.get_theorem()
    expect thm.name to be "gcd_fibonacci"
    expect thm.params[0] to be "m : Nat"
    expect thm.params[1] to be "n : Nat"

    set forall_m to thm.statement
    expect forall_m.kind to be "forall"
    expect forall_m.param to be "m"
    expect forall_m.type to be "Nat"

    set forall_n to forall_m.body
    expect forall_n.kind to be "forall"
    expect forall_n.param to be "n"
    expect forall_n.type to be "Nat"

    set identity to forall_n.body
    expect identity.kind to be "equals"
    expect identity.left.kind to be "predicate"
    expect identity.left.name to be "Gcd"
    expect length(identity.left.args) to be 2
    expect identity.left.args[0].name to be "fib m"
    expect identity.left.args[1].name to be "fib n"
    expect identity.right.kind to be "app"
    expect identity.right.fn.name to be "fib"
    expect identity.right.arg.kind to be "predicate"
    expect identity.right.arg.name to be "Gcd"
    expect identity.right.arg.args[0].name to be "m"
    expect identity.right.arg.args[1].name to be "n"
end

test "gcd fibonacci preserves the recursive fib definition"
    import GcdFibonacci as gf

    set definition to gf.get_fib_definition()
    expect definition.sequence to be "fib"
    expect length(definition.equations) to be 3

    set fib_zero to definition.equations[0]
    expect fib_zero.left.kind to be "app"
    expect fib_zero.left.fn.name to be "fib"
    expect fib_zero.left.arg.name to be "0"
    expect fib_zero.right.name to be "0"

    set fib_one to definition.equations[1]
    expect fib_one.left.arg.name to be "1"
    expect fib_one.right.name to be "1"

    set fib_step to definition.equations[2]
    expect fib_step.left.arg.name to be "n + 2"
    expect fib_step.right.name to be "fib (n + 1) + fib n"

    set recurrence to gf.get_fib_recurrence()
    expect recurrence.sequence to be "fib"
    expect length(recurrence.equations) to be 3
end

test "gcd fibonacci theorem translates to plain english"
    import Rean as rean
    import GcdFibonacci as gf

    set translation to rean.translate_theorem(gf.get_theorem())
    expect contains(translation, "gcd_fibonacci") to be yes
    expect contains(translation, "for every natural number m") to be yes
    expect contains(translation, "for every natural number n") to be yes
    expect contains(translation, "the greatest common divisor of fib m and fib n") to be yes
    expect contains(translation, "fib applied to the greatest common divisor of m and n") to be yes
end

test "gcd fibonacci addition and divisibility lemmas are exposed"
    import Rean as rean
    import GcdFibonacci as gf

    set addition to gf.get_addition_lemma()
    expect addition.name to be "fib_add"
    set addition_stmt to addition.statement
    expect addition_stmt.kind to be "forall"
    expect addition_stmt.param to be "a"
    expect addition_stmt.body.kind to be "forall"
    expect addition_stmt.body.param to be "b"
    expect addition_stmt.body.body.kind to be "implies"
    expect addition_stmt.body.body.premise.kind to be "greater_than"
    expect addition_stmt.body.body.premise.left.kind to be "var"
    expect addition_stmt.body.body.premise.left.name to be "b"
    expect addition_stmt.body.body.premise.right.kind to be "const"
    expect addition_stmt.body.body.premise.right.name to be "0"
    expect addition_stmt.body.body.conclusion.kind to be "equals"
    set addition_text to rean.translate_theorem(addition)
    expect contains(addition_text, "fib (a + b)") to be yes
    expect contains(addition_text, "fib (a + 1) * fib b + fib a * fib (b - 1)") to be yes
    expect contains(addition_text, "if b is greater than 0, then") to be yes
    expect contains(addition_text, "if 0 is greater than") to be no

    set coprime to gf.get_coprime_lemma()
    expect coprime.name to be "fib_coprime_succ"
    expect coprime.statement.kind to be "forall"
    expect coprime.statement.body.kind to be "equals"

    set shift to gf.get_gcd_add_lemma()
    expect shift.name to be "fib_gcd_add"
    expect shift.statement.kind to be "forall"
    expect shift.statement.body.body.kind to be "implies"
    expect shift.statement.body.body.premise.left.name to be "m"
    expect shift.statement.body.body.premise.right.name to be "0"
    set shift_text to rean.translate_theorem(shift)
    expect contains(shift_text, "fib (n + m)") to be yes
    expect contains(shift_text, "fib n") to be yes
    expect contains(shift_text, "if m is greater than 0") to be yes
    expect contains(shift_text, "if 0 is greater than") to be no

    set step to gf.get_gcd_step_lemma()
    expect step.name to be "fib_gcd_mod"
    expect step.statement.body.body.kind to be "implies"
    expect step.statement.body.body.premise.left.name to be "m"
    expect step.statement.body.body.premise.right.name to be "0"
    set step_text to rean.translate_theorem(step)
    expect contains(step_text, "fib (n % m)") to be yes
    expect contains(step_text, "if m is greater than 0") to be yes
    expect contains(step_text, "if 0 is greater than") to be no

    set divisibility to gf.get_divisibility_lemma()
    expect divisibility.name to be "fib_dvd_of_dvd"
    expect divisibility.statement.kind to be "forall"
    expect divisibility.statement.body.body.kind to be "implies"
    expect divisibility.statement.body.body.premise.kind to be "predicate"
    expect divisibility.statement.body.body.premise.name to be "Dvd"
    expect divisibility.statement.body.body.conclusion.name to be "Dvd"
    set divisibility_text to rean.translate_theorem(divisibility)
    expect contains(divisibility_text, "m divides n") to be yes
    expect contains(divisibility_text, "fib m divides fib n") to be yes

    set lemmas to gf.get_lemmas()
    expect length(lemmas) to be 5
    expect lemmas[0].name to be "fib_add"
    expect lemmas[4].name to be "fib_dvd_of_dvd"
end

test "gcd fibonacci theorem passes the structural soundness audit"
    import Rean as rean
    import GcdFibonacci as gf

    set report to rean.audit(gf.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "gcd_fibonacci") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no

    set lemmas to gf.get_lemmas()
    set i to 0
    while i < length(lemmas)
        expect rean.audit(lemmas[i]).sound to be yes
        set i to i + 1
    end
end

test "gcd fibonacci proof walkthrough follows the Euclidean induction"
    import Rean as rean
    import GcdFibonacci as gf

    set walk to rean.explain_proof(gf.get_theorem())

    expect contains(walk, "Nat.gcd.induction") to be yes
    expect contains(walk, "Nat.gcd_rec") to be yes
    expect contains(walk, "fib_gcd_mod") to be yes
    expect contains(walk, "fib_add") to be yes
    expect contains(walk, "exact ih") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "gcd fibonacci statement survives a JSON AST roundtrip"
    import Rean as rean
    import GcdFibonacci as gf

    set statement to gf.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.kind to be "forall"
    expect restored.body.body.kind to be "equals"
    expect restored.body.body.left.kind to be "predicate"
    expect restored.body.body.left.name to be "Gcd"
    expect restored.body.body.left.args[0].name to be "fib m"
    expect restored.body.body.right.arg.name to be "Gcd"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "gcd fibonacci module delegates its roundtrip verification"
    import Rean as rean
    import GcdFibonacci as gf

    set report to gf.verify_roundtrip()

    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "m"
    expect contains(report.text, "\"gcd_fibonacci\"") to be no
    expect contains(report.text, "\"Gcd\"") to be yes
end

test "gcd fibonacci roundtrip rejects invalid and oversized ASTs"
    import Rean as rean

    set invalid to rean.verify_roundtrip_ast({ kind: "equals", left: { kind: "var", name: "x" } })
    expect invalid.ok to be no
    expect contains(invalid.reason, "failed validation") to be yes

    set node_args to []
    set i to 0
    while i < 5000
        set node_args to push(node_args, { kind: "var", name: "x" })
        set i to i + 1
    end

    set boundary_low to rean.validate_ast({ kind: "predicate", name: "Bulk", args: take(node_args, 4999) })
    expect boundary_low.valid to be yes
    set boundary_high to rean.validate_ast({ kind: "predicate", name: "Bulk", args: node_args })
    expect boundary_high.valid to be yes

    set text_args to []
    set j to 0
    while j < 10000
        set text_args to push(text_args, "x")
        set j to j + 1
    end
    set over_limit to rean.validate_ast({ kind: "predicate", name: "Bulk", args: text_args })
    expect over_limit.valid to be no
    expect contains(over_limit.error, "maximum node count") to be yes

    set oversized to rean.verify_roundtrip_ast({ kind: "predicate", name: "Bulk", args: text_args })
    expect oversized.ok to be no
    expect contains(oversized.reason, "maximum node count") to be yes
end

test "gcd fibonacci validator rejects malformed gcd and divisibility nodes"
    import Rean as rean

    set missing_gcd_arg to rean.validate_ast({ kind: "predicate", name: "Gcd" })
    expect missing_gcd_arg.valid to be no

    set missing_dvd_arg to rean.validate_ast({ kind: "predicate", name: "Dvd", args: 42 })
    expect missing_dvd_arg.valid to be no

    set missing_equals to rean.validate_ast({ kind: "equals", left: { kind: "var", name: "x" } })
    expect missing_equals.valid to be no

    set good_gcd to rean.validate_ast({ kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "m" }, { kind: "var", name: "n" }] })
    expect good_gcd.valid to be yes
end

test "gcd fibonacci validator enforces exactly two arguments for gcd and divides"
    import Rean as rean

    set gcd_one to rean.validate_ast({ kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "m" }] })
    expect gcd_one.valid to be no
    expect contains(gcd_one.error, "exactly 2") to be yes

    set gcd_three to rean.validate_ast({ kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }, { kind: "var", name: "c" }] })
    expect gcd_three.valid to be no

    set nat_gcd_one to rean.validate_ast({ kind: "predicate", name: "Nat.gcd", args: [{ kind: "var", name: "m" }] })
    expect nat_gcd_one.valid to be no

    set dvd_one to rean.validate_ast({ kind: "predicate", name: "Dvd", args: [{ kind: "var", name: "m" }] })
    expect dvd_one.valid to be no

    set dvd_three to rean.validate_ast({ kind: "predicate", name: "Dvd", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }, { kind: "var", name: "c" }] })
    expect dvd_three.valid to be no

    set nat_dvd_one to rean.validate_ast({ kind: "predicate", name: "Nat.dvd", args: [{ kind: "var", name: "m" }] })
    expect nat_dvd_one.valid to be no

    set gcd_two to rean.validate_ast({ kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "m" }, { kind: "var", name: "n" }] })
    expect gcd_two.valid to be yes
    set dvd_two to rean.validate_ast({ kind: "predicate", name: "Dvd", args: [{ kind: "var", name: "m" }, { kind: "var", name: "n" }] })
    expect dvd_two.valid to be yes

    set bad_theorem to {
        kind: "theorem",
        name: "unary_gcd_conjecture",
        params: [],
        statement: { kind: "forall", param: "m", type: "Nat", body: { kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "m" }] } },
        proof_steps: [{ kind: "tactic_step", tactic: "intro m", explanation: "Fix m." }]
    }
    expect rean.audit(bad_theorem).sound to be no
end

test "gcd fibonacci translation rejects wrong arity and isolates nested arguments"
    import Rean as rean
    import GcdFibonacci as gf

    set unary_gcd to rean.translate({ kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "m" }] })
    expect contains(unary_gcd, "invalid") to be yes
    expect contains(unary_gcd, "Gcd") to be yes
    expect contains(unary_gcd, "greatest common divisor") to be no

    set ternary_gcd to rean.translate({ kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "alpha" }, { kind: "var", name: "beta" }, { kind: "var", name: "gamma" }] })
    expect contains(ternary_gcd, "invalid") to be yes
    expect contains(ternary_gcd, "gamma") to be no

    set unary_dvd to rean.translate({ kind: "predicate", name: "Dvd", args: [{ kind: "var", name: "m" }] })
    expect contains(unary_dvd, "invalid") to be yes
    expect contains(unary_dvd, "divides") to be no

    set nested_gcd to {
        kind: "predicate",
        name: "Gcd",
        args: [
            { kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "a" }, { kind: "var", name: "b" }] },
            { kind: "predicate", name: "Gcd", args: [{ kind: "var", name: "c" }, { kind: "var", name: "d" }] }
        ]
    }
    set nested_text to rean.translate(nested_gcd)
    expect nested_text to be "the greatest common divisor of the greatest common divisor of a and b and the greatest common divisor of c and d"

    set prime_left to rean.translate({ kind: "predicate", name: "Gcd", args: [{ kind: "predicate", name: "Prime", args: [{ kind: "var", name: "m" }] }, { kind: "var", name: "n" }] })
    expect prime_left to be "the greatest common divisor of m is a prime number and n"
    expect contains(prime_left, "is a prime number is a prime number") to be no

    set divisibility_text to rean.translate_theorem(gf.get_divisibility_lemma())
    expect contains(divisibility_text, "m divides n") to be yes
    expect contains(divisibility_text, "fib m divides fib n") to be yes
end

test "gcd fibonacci Lean source declares expected lemmas and edge cases"
    set lean_src to files_read("lean/gcd_fibonacci.lean")

    expect contains(lean_src, "def fib : Nat") to be yes
    expect contains(lean_src, "theorem fib_add_two") to be yes
    expect contains(lean_src, "theorem fib_add_succ") to be yes
    expect contains(lean_src, "theorem fib_add ") to be yes
    expect contains(lean_src, "theorem fib_coprime_succ") to be yes
    expect contains(lean_src, "theorem fib_gcd_add") to be yes
    expect contains(lean_src, "theorem fib_gcd_mul_add") to be yes
    expect contains(lean_src, "theorem fib_gcd_mod") to be yes
    expect contains(lean_src, "theorem fib_dvd_of_dvd") to be yes
    expect contains(lean_src, "theorem gcd_fibonacci ") to be yes
    expect contains(lean_src, "theorem gcd_fibonacci_forall") to be yes
    expect contains(lean_src, "Nat.gcd (fib m) (fib n) = fib (Nat.gcd m n)") to be yes
    expect contains(lean_src, "Nat.gcd_rec") to be yes
    expect contains(lean_src, "Nat.gcd.induction") to be yes
    expect contains(lean_src, "#print axioms gcd_fibonacci") to be yes
    expect contains(lean_src, "Lean.collectAxioms") to be yes
    expect contains(lean_src, "unexpected axioms") to be yes
    expect contains(lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
    expect contains(lean_src, "Nat.gcd (fib 0) (fib 0) = fib (Nat.gcd 0 0)") to be yes
    expect contains(lean_src, "Nat.gcd (fib 0) (fib 5) = fib (Nat.gcd 0 5)") to be yes
    expect contains(lean_src, "Nat.gcd (fib 5) (fib 0) = fib (Nat.gcd 5 0)") to be yes
    expect contains(lean_src, "Nat.gcd (fib 12) (fib 18) = fib (Nat.gcd 12 18)") to be yes
    expect contains(lean_src, "Nat.gcd (fib 10) (fib 15) ≠ fib 1") to be yes
    expect contains(lean_src, "fib 10 ∣ fib 20") to be yes
    expect contains(lean_src, "¬ fib 4 ∣ fib 10") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
    expect contains(lean_src, "sorryAx") to be no
end
