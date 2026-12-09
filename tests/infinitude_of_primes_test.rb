// Tests for Euclid's Infinitude of Primes component

test "infinitude of primes theorem mirrors the Lean statement"
    import InfinitudeOfPrimes as infinitude

    set thm to infinitude.get_theorem()
    expect thm.name to be "infinitude_of_primes"
    expect length(thm.params) to be 1
    expect thm.params[0] to be "n : Nat"

    set stmt to thm.statement
    expect stmt.kind to be "forall"
    expect stmt.param to be "n"
    expect stmt.type to be "Nat"

    set exists_p to stmt.body
    expect exists_p.kind to be "exists"
    expect exists_p.param to be "p"
    expect exists_p.type to be "Nat"

    set conjunction to exists_p.body
    expect conjunction.kind to be "and"
    expect conjunction.left.kind to be "greater_than"
    expect conjunction.left.left.name to be "p"
    expect conjunction.left.right.name to be "n"
    expect conjunction.right.kind to be "predicate"
    expect conjunction.right.name to be "Prime"
    expect conjunction.right.args[0].name to be "p"
end

test "infinitude of primes exposes the construction and imports"
    import InfinitudeOfPrimes as infinitude

    set candidate to infinitude.get_factorial_candidate()
    expect candidate.kind to be "var"
    expect candidate.name to be "fact n + 1"
    expect infinitude.get_candidate().name to be "fact n + 1"

    set bound to infinitude.get_prime_exceeds_n()
    expect bound.kind to be "greater_than"
    expect bound.left.name to be "p"
    expect bound.right.name to be "n"

    set imports to infinitude.get_imports()
    expect is_list(imports) to be yes
    expect length(imports) to be 4
    expect imports[0] to be "Init"
    expect imports[1] to be "Init.Data.Nat.Lemmas"
    expect imports[2] to be "Init.Data.Nat.Dvd"
    expect imports[3] to be "Init.Omega"
    expect infinitude.get_theorem().imports[0] to be "Init"
    expect length(infinitude.get_theorem().imports) to be 4

    set dependencies to infinitude.get_dependencies()
    expect is_list(dependencies) to be yes
    expect length(dependencies) to be 4
    expect dependencies[0] to be "Nat.Prime"
    expect dependencies[1] to be "Nat.strongRecOn"
    expect dependencies[2] to be "Nat.dvd_sub"
    expect dependencies[3] to be "Nat.dvd_one"
end

test "infinitude of primes translates to plain english"
    import Rean as rean
    import InfinitudeOfPrimes as infinitude

    set thm to infinitude.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect contains(translation, "infinitude_of_primes") to be yes
    expect contains(translation, "for every natural number n") to be yes
    expect contains(translation, "there exists some natural number p") to be yes
    expect contains(translation, "p is greater than n") to be yes
    expect contains(translation, "p is a prime number") to be yes
end

test "infinitude of primes passes the structural soundness audit"
    import Rean as rean
    import InfinitudeOfPrimes as infinitude

    set report to rean.audit(infinitude.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "infinitude_of_primes") to be yes
    expect contains(report.reason, "structural") to be yes
end

test "infinitude of primes proof walkthrough follows Euclid's argument"
    import Rean as rean
    import InfinitudeOfPrimes as infinitude

    set walk to rean.explain_proof(infinitude.get_theorem())

    expect contains(walk, "intro n") to be yes
    expect contains(walk, "fact n + 1") to be yes
    expect contains(walk, "exists_prime_dvd") to be yes
    expect contains(walk, "Nat.le_of_not_lt") to be yes
    expect contains(walk, "hppos : 0 < p") to be yes
    expect contains(walk, "dvd_fact hppos hpn") to be yes
    expect contains(walk, "Nat.dvd_sub") to be yes
    expect contains(walk, "Nat.dvd_one") to be yes
    expect contains(walk, "Q.E.D.") to be yes

    set steps to infinitude.get_proof_steps()
    set pos_index to -1
    set dvdfact_index to -1
    set step_index to 0
    while step_index < length(steps)
        if contains(steps[step_index].tactic, "hppos : 0 < p") then
            set pos_index to step_index
        end
        if contains(steps[step_index].tactic, "dvd_fact hppos hpn") then
            set dvdfact_index to step_index
        end
        set step_index to step_index + 1
    end
    expect pos_index to be 5
    expect dvdfact_index to be 6
    expect pos_index < dvdfact_index to be yes
end

test "infinitude of primes prime-first alternative statement stays auditable"
    import Rean as rean
    import InfinitudeOfPrimes as infinitude

    set alt to infinitude.get_theorem_prime_first()
    expect alt.name to be "infinitude_of_primes"
    expect alt.statement.kind to be "forall"
    expect alt.statement.body.kind to be "exists"
    expect alt.statement.body.body.kind to be "and"
    expect alt.statement.body.body.left.kind to be "predicate"
    expect alt.statement.body.body.left.name to be "Prime"
    expect alt.statement.body.body.right.kind to be "greater_than"
    expect rean.audit(alt).sound to be yes

    set alt_translation to rean.translate_theorem(alt)
    expect contains(alt_translation, "p is a prime number") to be yes
    expect contains(alt_translation, "p is greater than n") to be yes

    set report to infinitude.verify_canonical_roundtrip()
    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.body.body.left.kind to be "predicate"
end

test "infinitude of primes statement survives a JSON AST roundtrip"
    import Rean as rean
    import InfinitudeOfPrimes as infinitude

    set statement to infinitude.get_statement()
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.param to be "n"
    expect restored.body.kind to be "exists"
    expect restored.body.body.kind to be "and"
    expect restored.body.body.left.kind to be "greater_than"
    expect restored.body.body.right.name to be "Prime"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "infinitude of primes module exposes its own roundtrip verification"
    import InfinitudeOfPrimes as infinitude

    set report to infinitude.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "n"
    expect contains(report.text, "\"forall\"") to be yes
end

test "infinitude of primes Lean source is proof-complete and covers Euclid"
    set lean_src to files_read("lean/infinitude_of_primes.lean")

    expect contains(lean_src, "def Prime") to be yes
    expect contains(lean_src, "def fact") to be yes
    expect contains(lean_src, "theorem fact_pos") to be yes
    expect contains(lean_src, "theorem dvd_fact") to be yes
    expect contains(lean_src, "theorem exists_prime_dvd") to be yes
    expect contains(lean_src, "theorem infinitude_of_primes") to be yes
    expect contains(lean_src, "∀ n : Nat, ∃ p : Nat, n < p ∧ Nat.Prime p") to be yes
    expect contains(lean_src, "Nat.strongRecOn") to be yes
    expect contains(lean_src, "Nat.dvd_sub") to be yes
    expect contains(lean_src, "import Lean.Elab.Command") to be yes
    expect contains(lean_src, "#print axioms infinitude_of_primes") to be yes
    expect contains(lean_src, "Lean.collectAxioms") to be yes
    expect contains(lean_src, "unexpected axioms") to be yes
    expect contains(lean_src, "``InfinitudeOfPrimes.infinitude_of_primes") to be yes
    expect contains(lean_src, "``InfinitudeOfPrimes.exists_prime_dvd") to be yes
    expect contains(lean_src, "allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]") to be yes
    expect contains(lean_src, "fact 0 = 1") to be yes
    expect contains(lean_src, "fact 5 = 120") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
    expect contains(lean_src, "sorryAx") to be no
    expect contains(lean_src, "native_decide") to be no
    expect contains(lean_src, "implemented_by") to be no
    expect contains(lean_src, "ofReduceBool") to be no
    expect contains(lean_src, "axiom ") to be no
    expect contains(lean_src, "constant ") to be no
    expect contains(lean_src, "opaque ") to be no
    expect contains(lean_src, "unsafe ") to be no
    expect contains(lean_src, "extern ") to be no
end

test "infinitude of primes module and theorem mirrors are identical"
    expect files_read("modules/InfinitudeOfPrimes.rb") to be files_read("theorems/infinitude_of_primes.rb")
end

test "infinitude of primes module roundtrip rejects nil, primitives, malformed, unsafe, and oversized inputs"
    import InfinitudeOfPrimes as infinitude

    set nil_report to infinitude._roundtrip(nothing)
    expect nil_report.ok to be no
    expect contains(nil_report.reason, "empty") to be yes

    expect infinitude._roundtrip(5).ok to be no
    expect infinitude._roundtrip("n").ok to be no
    expect infinitude._roundtrip([]).ok to be no

    set missing_body to infinitude._roundtrip({ kind: "forall", param: "n", type: "Nat" })
    expect missing_body.ok to be no
    expect contains(missing_body.reason, "validation") to be yes

    set wrong_arity to infinitude._roundtrip({ kind: "exists", param: "p", type: "Nat", body: { kind: "predicate", name: "Prime", args: [{ kind: "var", name: "p" }, { kind: "var", name: "n" }] } })
    expect wrong_arity.ok to be no
    expect contains(wrong_arity.reason, "requires exactly 1") to be yes

    set unsafe_binder to infinitude._roundtrip({ kind: "forall", param: "../../etc/passwd", type: "Nat", body: { kind: "var", name: "n" } })
    expect unsafe_binder.ok to be no
    expect contains(unsafe_binder.reason, "not a valid identifier") to be yes

    set unknown_kind to infinitude._roundtrip({ kind: "bogus" })
    expect unknown_kind.ok to be no

    set oversized_name to ""
    set oversized_i to 0
    while oversized_i < 5000
        set oversized_name to oversized_name + "x"
        set oversized_i to oversized_i + 1
    end
    set oversized to infinitude._roundtrip({ kind: "var", name: oversized_name })
    expect oversized.ok to be no
    expect contains(oversized.reason, "maximum length") to be yes

    set deep to { kind: "var", name: "n" }
    set deep_i to 0
    while deep_i < 300
        set deep to { kind: "forall", param: "n", type: "Nat", body: deep }
        set deep_i to deep_i + 1
    end
    set deep_report to infinitude._roundtrip(deep)
    expect deep_report.ok to be no
    expect contains(deep_report.reason, "depth") to be yes

    expect infinitude.verify_roundtrip().ok to be yes
    expect infinitude.verify_canonical_roundtrip().ok to be yes
end

test "infinitude of primes audit rejects trust escapes, unicode evasion, and binder type drift"
    import Rean as rean
    import InfinitudeOfPrimes as infinitude

    set thm to infinitude.get_theorem()

    set escapes to ["sorry", "admit", "sorryAx", "native_decide", "ofReduceBool", "implemented_by", "axiom", "constant", "opaque", "unsafe", "extern"]
    set escape_index to 0
    while escape_index < length(escapes)
        set escaped_thm to { kind: "theorem", name: "infinitude_of_primes", params: thm.params, statement: thm.statement, proof_steps: [ { kind: "tactic_step", tactic: escapes[escape_index], explanation: "pretend" } ] }
        set escape_report to rean.audit(escaped_thm)
        expect escape_report.sound to be no
        expect contains(escape_report.reason, "forbidden trust escape") to be yes
        set escape_index to escape_index + 1
    end

    set unicode_sorry to { kind: "theorem", name: "infinitude_of_primes", params: thm.params, statement: thm.statement, proof_steps: [ { kind: "tactic_step", tactic: "sorr\u200By", explanation: "pretend" } ] }
    set unicode_report to rean.audit(unicode_sorry)
    expect unicode_report.sound to be no
    expect contains(unicode_report.reason, "forbidden trust escape") to be yes

    set drifted_statement to { kind: "forall", param: "n", type: "Bool", body: { kind: "exists", param: "p", type: "Nat", body: { kind: "and", left: { kind: "greater_than", left: { kind: "var", name: "p" }, right: { kind: "var", name: "n" } }, right: { kind: "predicate", name: "Prime", args: [{ kind: "var", name: "p" }] } } } }
    set drifted_thm to { kind: "theorem", name: "infinitude_of_primes", params: ["n : Nat"], statement: drifted_statement, proof_steps: [ { kind: "tactic_step", tactic: "intro n", explanation: "Fix n." } ] }
    set drift_report to rean.audit(drifted_thm)
    expect drift_report.sound to be no
    expect contains(drift_report.reason, "type") to be yes

    set empty_steps_thm to { kind: "theorem", name: "infinitude_of_primes", params: thm.params, statement: thm.statement, proof_steps: [] }
    expect rean.audit(empty_steps_thm).sound to be no

    set many_steps to []
    set many_i to 0
    while many_i < 2049
        set many_steps to push(many_steps, { kind: "tactic_step", tactic: "omega", explanation: "close the branch" })
        set many_i to many_i + 1
    end
    set many_steps_thm to { kind: "theorem", name: "infinitude_of_primes", params: thm.params, statement: thm.statement, proof_steps: many_steps }
    set many_report to rean.audit(many_steps_thm)
    expect many_report.sound to be no
    expect contains(many_report.reason, "maximum step count") to be yes

    set oversized_tactic to ""
    set oversized_tactic_i to 0
    while oversized_tactic_i < 100001
        set oversized_tactic to oversized_tactic + "x"
        set oversized_tactic_i to oversized_tactic_i + 1
    end
    set oversized_step_thm to { kind: "theorem", name: "infinitude_of_primes", params: thm.params, statement: thm.statement, proof_steps: [ { kind: "tactic_step", tactic: oversized_tactic, explanation: "oversized" } ] }
    set oversized_step_report to rean.audit(oversized_step_thm)
    expect oversized_step_report.sound to be no
    expect contains(oversized_step_report.reason, "maximum size") to be yes

    expect rean.audit(nothing).sound to be no
    expect rean.audit(5).sound to be no
end

test "infinitude of primes display bounds oversized names and neutralizes html tags"
    import Rean as rean
    import InfinitudeOfPrimes as infinitude

    set huge_name to ""
    set huge_i to 0
    while huge_i < 5000
        set huge_name to huge_name + "x"
        set huge_i to huge_i + 1
    end
    set huge_thm to { kind: "theorem", name: huge_name, params: infinitude.get_theorem().params, statement: infinitude.get_theorem().statement, proof_steps: infinitude.get_theorem().proof_steps }
    set huge_translation to rean.translate_theorem(huge_thm)
    expect contains(huge_translation, "<oversized theorem name>") to be yes
    expect length(huge_translation) < 2000 to be yes
    set huge_walk to rean.explain_proof(huge_thm)
    expect contains(huge_walk, "<oversized theorem name>") to be yes

    set html_thm to { kind: "theorem", name: "infinitude_of_primes", params: infinitude.get_theorem().params, statement: infinitude.get_theorem().statement, proof_steps: [ { kind: "tactic_step", tactic: "exact <script>alert(1)</script>", explanation: "<img src=x onerror=alert(1)>" }, { kind: "tactic_step", tactic: "have h : 0 < n", explanation: "Keep the ordinary comparison readable." } ] }
    set html_walk to rean.explain_proof(html_thm)
    expect contains(html_walk, "<script") to be no
    expect contains(html_walk, "<img") to be no
    expect contains(html_walk, "0 < n") to be yes

    expect rean.translate_theorem(nothing) to be "Theorem: unavailable"
    expect rean.translate_theorem(5) to be "Theorem: unavailable"
    expect rean.explain_proof(nothing) to be "Proof Walkthrough: unavailable"
    expect rean.explain_proof("n") to be "Proof Walkthrough: unavailable"
end
