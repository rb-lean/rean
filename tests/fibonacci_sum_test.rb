// Tests for the Sum of the First n Fibonacci Numbers component

test "fibonacci sum theorem mirrors the Lean range identity"
    import FibonacciSum as fib

    set thm to fib.get_theorem()
    expect thm.name to be "fibonacci_sum"
    expect thm.params[0] to be "n : Nat"

    set n_forall to thm.statement
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set identity to n_forall.body
    expect identity.kind to be "equals"

    set sum_expr to identity.left
    expect sum_expr.kind to be "sum_range"
    expect sum_expr.binder to be "i"
    expect sum_expr.domain.kind to be "const"
    expect sum_expr.domain.name to be "range n"
    expect sum_expr.body.kind to be "var"
    expect sum_expr.body.name to be "fib i"

    set closed_form to identity.right
    expect closed_form.kind to be "var"
    expect closed_form.name to be "fib (n + 1) - 1"
end

test "fibonacci sum preserves the recursive fib definition"
    import FibonacciSum as fib

    set definition to fib.get_fib_definition()
    expect definition.sequence to be "fib"
    expect length(definition.equations) to be 3

    set fib_zero to definition.equations[0]
    expect fib_zero.kind to be "equals"
    expect fib_zero.left.kind to be "app"
    expect fib_zero.left.fn.name to be "fib"
    expect fib_zero.left.arg.name to be "0"
    expect fib_zero.right.kind to be "const"
    expect fib_zero.right.name to be "0"

    set fib_one to definition.equations[1]
    expect fib_one.left.arg.name to be "1"
    expect fib_one.right.name to be "1"

    set fib_step to definition.equations[2]
    expect fib_step.left.kind to be "app"
    expect fib_step.left.fn.name to be "fib"
    expect fib_step.left.arg.name to be "n + 2"
    expect fib_step.right.kind to be "var"
    expect fib_step.right.name to be "fib (n + 1) + fib n"
end

test "fibonacci sum theorem translates to plain english"
    import Rean as rean
    import FibonacciSum as fib

    set thm to fib.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'fibonacci_sum': for every natural number n, the sum over i in range n of fib i is equal to fib (n + 1) - 1 holds"
end

test "fibonacci sum theorem passes the structural soundness audit"
    import Rean as rean
    import FibonacciSum as fib

    set report to rean.audit(fib.get_theorem())

    expect report.sound to be yes
    expect report.kernel_verified to be no
    expect report.verification to be "structural"
    expect contains(report.reason, "fibonacci_sum") to be yes
    expect contains(report.reason, "structural") to be yes
    expect contains(report.reason, "kernel-verified") to be no
end

test "fibonacci sum proof walkthrough follows the Lean induction"
    import Rean as rean
    import FibonacciSum as fib

    set walk to rean.explain_proof(fib.get_theorem())

    expect contains(walk, "induction n with") to be yes
    expect contains(walk, "fibSum_succ") to be yes
    expect contains(walk, "fibSum_add_one") to be yes
    expect contains(walk, "fib_add_two") to be yes
    expect contains(walk, "fib_add_two_ge_one") to be yes
    expect contains(walk, "fib_pos") to be yes
    expect contains(walk, "omega") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "fibonacci sum statement survives a JSON AST roundtrip"
    import Rean as rean
    import FibonacciSum as fib

    set statement to fib.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.kind to be "equals"
    expect restored.body.left.kind to be "sum_range"
    expect restored.body.left.binder to be "i"
    expect restored.body.left.domain.name to be "range n"
    expect restored.body.left.body.name to be "fib i"
    expect restored.body.right.kind to be "var"
    expect restored.body.right.name to be "fib (n + 1) - 1"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text
end

test "fibonacci sum module exposes its own roundtrip verification"
    import FibonacciSum as fib

    set report to fib.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "n"
    expect contains(report.text, "\"fibonacci_sum\"") to be no
    expect contains(report.text, "\"sum_range\"") to be yes
end

test "fibonacci sum validator rejects malformed sum nodes"
    import Rean as rean

    set missing_binder to rean.validate_ast({ kind: "sum_range", binder: "", domain: { kind: "const", name: "range n" }, body: { kind: "var", name: "fib i" } })
    expect missing_binder.valid to be no
    expect contains(missing_binder.error, "sum_range") to be yes

    set missing_body to rean.validate_ast({ kind: "sum_range", binder: "i", domain: { kind: "const", name: "range n" } })
    expect missing_body.valid to be no
end

test "fibonacci sum Lean source is proof-complete and covers edge cases"
    set lean_src to files_read("lean/fibonacci_sum.lean")

    expect contains(lean_src, "def fib : Nat") to be yes
    expect contains(lean_src, "def fibSum") to be yes
    expect contains(lean_src, "theorem fib_add_two") to be yes
    expect contains(lean_src, "theorem fibSum_succ") to be yes
    expect contains(lean_src, "theorem fib_add_two_ge_one") to be yes
    expect contains(lean_src, "theorem fibSum_add_one") to be yes
    expect contains(lean_src, "theorem fibonacci_sum") to be yes
    expect contains(lean_src, "theorem fibonacci_sum_list") to be yes
    expect contains(lean_src, "theorem fibonacci_sum_forall") to be yes
    expect contains(lean_src, "#print axioms fibonacci_sum") to be yes
    expect contains(lean_src, "fibSum 0 = 0") to be yes
    expect contains(lean_src, "fibSum 5 = 7") to be yes
    expect contains(lean_src, "fibSum 10 = 88") to be yes
    expect contains(lean_src, "fibSum 5 ≠ 6") to be yes
    expect contains(lean_src, "fibSum 10 ≠ 87") to be yes
    expect contains(lean_src, "sorry") to be no
    expect contains(lean_src, "admit") to be no
end
