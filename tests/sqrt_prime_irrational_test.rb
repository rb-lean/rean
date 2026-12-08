// Tests for the Irrationality of the Square Root of a Prime theorem component

test "sqrt prime irrational theorem mirrors the reduced no-solution statement"
    import SqrtPrimeIrrational as sqrt_prime

    set thm to sqrt_prime.get_theorem()
    expect thm.name to be "sqrt_prime_irrational"
    expect thm.params[0] to be "p : Nat"
    expect thm.params[1] to be "hp : Nat.Prime p"

    set stmt to thm.statement
    expect stmt.kind to be "forall"
    expect stmt.param to be "p"
    expect stmt.type to be "Nat"

    set prime_impl to stmt.body
    expect prime_impl.kind to be "implies"
    expect prime_impl.premise.kind to be "predicate"
    expect prime_impl.premise.name to be "Prime"
    expect prime_impl.premise.args[0].name to be "p"

    set neg to prime_impl.conclusion
    expect neg.kind to be "not"
    set exists_a to neg.operand
    expect exists_a.kind to be "exists"
    expect exists_a.param to be "a"
    set exists_b to exists_a.body
    expect exists_b.kind to be "exists"
    expect exists_b.param to be "b"

    set conjunction to exists_b.body
    expect conjunction.kind to be "and"

    set coprime_and_positivity to conjunction.left
    expect coprime_and_positivity.kind to be "and"
    expect coprime_and_positivity.left.kind to be "predicate"
    expect coprime_and_positivity.left.name to be "Nat.Coprime"
    expect coprime_and_positivity.left.args[0].name to be "a"
    expect coprime_and_positivity.left.args[1].name to be "b"
    expect coprime_and_positivity.right.kind to be "greater_than"
    expect coprime_and_positivity.right.left.name to be "b"
    expect coprime_and_positivity.right.right.name to be "0"

    set equation to conjunction.right
    expect equation.kind to be "equals"
    expect equation.left.name to be "a*a"
    expect equation.right.name to be "p*b*b"
end

test "sqrt prime irrational general theorem has the literal no-solution form"
    import SqrtPrimeIrrational as sqrt_prime

    set thm to sqrt_prime.get_general_theorem()
    expect thm.name to be "sqrt_prime_irrational_general"
    expect thm.params[0] to be "p : Nat"
    expect thm.params[1] to be "hp : Nat.Prime p"

    set stmt to thm.statement
    expect stmt.kind to be "forall"
    expect stmt.param to be "p"
    expect stmt.body.kind to be "implies"
    expect stmt.body.premise.name to be "Prime"
    expect stmt.body.conclusion.kind to be "not"
    set exists_a to stmt.body.conclusion.operand
    expect exists_a.kind to be "exists"
    expect exists_a.param to be "a"
    set exists_b to exists_a.body
    expect exists_b.kind to be "exists"
    expect exists_b.param to be "b"
    set conjunction to exists_b.body
    expect conjunction.kind to be "and"
    expect conjunction.left.kind to be "greater_than"
    expect conjunction.left.left.name to be "b"
    expect conjunction.left.right.name to be "0"
    expect conjunction.right.kind to be "equals"
    expect conjunction.right.left.name to be "a*a"
    expect conjunction.right.right.name to be "p*b*b"
end

test "sqrt prime irrational exposes the primality and coprimality reduction"
    import SqrtPrimeIrrational as sqrt_prime

    set imports to sqrt_prime.get_imports()
    expect is_list(imports) to be yes
    expect length(imports) to be 8
    expect contains(imports[0], "Init.Data.Nat.Gcd") to be yes
    expect contains(imports[1], "Init.Data.Nat.Coprime") to be yes
    expect imports[5] to be "Nat.Prime"
    expect imports[6] to be "Nat.Coprime.dvd_of_dvd_mul_left"
    expect imports[7] to be "Nat.dvd_gcd"

    set coprime to sqrt_prime.get_coprime_reduction()
    expect coprime.kind to be "predicate"
    expect coprime.name to be "Nat.Coprime"
    expect coprime.args[0].name to be "a"
    expect coprime.args[1].name to be "b"
    expect sqrt_prime.get_coprime_hypothesis().name to be "Nat.Coprime"
end

test "sqrt prime irrational theorem translates to plain english"
    import Rean as rean
    import SqrtPrimeIrrational as sqrt_prime

    set thm to sqrt_prime.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect contains(translation, "sqrt_prime_irrational") to be yes
    expect contains(translation, "for every natural number p") to be yes
    expect contains(translation, "p is a prime number") to be yes
    expect contains(translation, "it is not the case that") to be yes
    expect contains(translation, "there exists some natural number a") to be yes
    expect contains(translation, "there exists some natural number b") to be yes
    expect contains(translation, "a and b are coprime") to be yes
    expect contains(translation, "b is greater than 0") to be yes
    expect contains(translation, "a*a is equal to p*b*b") to be yes
end

test "sqrt prime irrational theorem passes the structural soundness audit"
    import Rean as rean
    import SqrtPrimeIrrational as sqrt_prime

    set report to rean.audit(sqrt_prime.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "sqrt_prime_irrational") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no
end

test "sqrt prime irrational proof walkthrough follows the divisibility chain"
    import Rean as rean
    import SqrtPrimeIrrational as sqrt_prime

    set walk to rean.explain_proof(sqrt_prime.get_theorem())

    expect contains(walk, "Nat.Coprime a b") to be yes
    expect contains(walk, "a*a = p*b*b") to be yes
    expect contains(walk, "euclid_lemma") to be yes
    expect contains(walk, "Nat.mul_left_cancel") to be yes
    expect contains(walk, "Nat.dvd_gcd") to be yes
    expect contains(walk, "Nat.dvd_one") to be yes
    expect contains(walk, "omega") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "sqrt prime irrational statements survive JSON AST roundtrips"
    import Rean as rean
    import SqrtPrimeIrrational as sqrt_prime

    set statement to sqrt_prime.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)
    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.conclusion.operand.body.body.right.kind to be "equals"
    expect restored.body.conclusion.operand.body.body.left.left.name to be "Nat.Coprime"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect sqrt_prime.verify_roundtrip().ok to be yes
    expect sqrt_prime.verify_general_roundtrip().ok to be yes
    expect sqrt_prime.get_general_theorem().statement.kind to be "forall"
end

test "sqrt prime irrational Lean source is proof-complete and covers the strategy"
    set lean_src to files_read("lean/sqrt_prime_irrational.lean")

    expect contains(lean_src, "def Prime") to be yes
    expect contains(lean_src, "theorem coprime_of_not_dvd") to be yes
    expect contains(lean_src, "theorem euclid_lemma") to be yes
    expect contains(lean_src, "Nat.gcd_dvd_left") to be yes
    expect contains(lean_src, "Nat.gcd_dvd_right") to be yes
    expect contains(lean_src, "Nat.Coprime.dvd_of_dvd_mul_left") to be yes
    expect contains(lean_src, "Nat.mul_left_cancel") to be yes
    expect contains(lean_src, "Nat.dvd_gcd") to be yes
    expect contains(lean_src, "Nat.dvd_one") to be yes
    expect contains(lean_src, "theorem sqrt_prime_irrational") to be yes
    expect contains(lean_src, "theorem sqrt_prime_irrational_general") to be yes
    expect contains(lean_src, "theorem sqrt_prime_irrational_forall") to be yes
    expect contains(lean_src, "¬ ∃ a b : Nat, 0 < b ∧ a*a = p*b*b") to be yes
    expect contains(lean_src, "#print axioms sqrt_prime_irrational") to be yes
    expect contains(lean_src, "#print axioms sqrt_prime_irrational_general") to be yes
    expect contains(lean_src, "#print axioms sqrt_prime_irrational_forall") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
    expect contains(lean_src, "sorryAx") to be no
    expect files_read("modules/SqrtPrimeIrrational.rb") to be files_read("theorems/sqrt_prime_irrational.rb")
end
