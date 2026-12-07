// Tests for the Finite Pigeonhole Principle theorem component

test "pigeonhole theorem mirrors the finite card-lt statement"
    import Pigeonhole as pigeon

    set thm to pigeon.get_theorem()
    expect thm.name to be "pigeonhole"

    set n_forall to thm.statement
    expect n_forall.kind to be "forall"
    expect n_forall.param to be "n"
    expect n_forall.type to be "Nat"

    set f_forall to n_forall.body
    expect f_forall.kind to be "forall"
    expect f_forall.param to be "f"
    expect f_forall.type to be "Function (Fin (n + 1)) (Fin n)"

    set a_exists to f_forall.body
    expect a_exists.kind to be "exists"
    expect a_exists.param to be "a"
    expect a_exists.type to be "Fin (n + 1)"

    set b_exists to a_exists.body
    expect b_exists.kind to be "exists"
    expect b_exists.param to be "b"
    expect b_exists.type to be "Fin (n + 1)"

    set collision to b_exists.body
    expect collision.kind to be "and"
    expect collision.left.kind to be "not"
    expect collision.left.operand.kind to be "equals"
    expect collision.left.operand.left.name to be "a"
    expect collision.left.operand.right.name to be "b"
    expect collision.right.kind to be "equals"
    expect collision.right.left.kind to be "app"
    expect collision.right.left.fn.name to be "f"
    expect collision.right.left.arg.name to be "a"
    expect collision.right.right.kind to be "app"
    expect collision.right.right.fn.name to be "f"
    expect collision.right.right.arg.name to be "b"
end

test "pigeonhole theorem translates to plain english"
    import Rean as rean
    import Pigeonhole as pigeon

    set thm to pigeon.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'pigeonhole': for every natural number n, for every assignment from n + 1 pigeons to n holes f, there exists some pigeon index a such that there exists some pigeon index b such that both it is not the case that a is equal to b and f applied to a is equal to f applied to b holds"
end

test "pigeonhole theorem passes the soundness audit"
    import Rean as rean
    import Pigeonhole as pigeon

    set report to rean.audit(pigeon.get_theorem())

    expect report.sound to be yes
    expect contains(report.reason, "pigeonhole") to be yes
    expect report.kernel_verified to be no
    expect contains(report.reason, "structural") to be yes
end

test "pigeonhole proof walkthrough follows the cardinality argument"
    import Rean as rean
    import Pigeonhole as pigeon

    set walk to rean.explain_proof(pigeon.get_theorem())

    expect contains(walk, "by_contra h_no_collision") to be yes
    expect contains(walk, "Function.Injective") to be yes
    expect contains(walk, "Fintype.card_le_of_injective") to be yes
    expect contains(walk, "omega") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end

test "pigeonhole statement survives a JSON AST roundtrip"
    import Rean as rean
    import Pigeonhole as pigeon

    set statement to pigeon.get_theorem().statement
    set before_text to rean.serialize_ast(statement)
    set restored to rean.deserialize_ast(before_text)
    set after_text to rean.serialize_ast(restored)

    expect after_text to be before_text
    expect restored.kind to be "forall"
    expect restored.body.body.body.body.right.left.fn.name to be "f"

    set report to rean.verify_roundtrip_ast(statement)
    expect report.ok to be yes
    expect contains(report.reason, "preserved") to be yes
    expect rean.serialize_ast(report.ast) to be before_text

    set alias_report to rean.verify_roundtrip(statement)
    expect alias_report.ok to be yes
    expect rean.serialize_ast(rean.roundtrip(statement)) to be before_text
end

test "pigeonhole module exposes its own roundtrip verification"
    import Pigeonhole as pigeon

    set report to pigeon.verify_roundtrip()

    expect report.ok to be yes
    expect report.ast.kind to be "forall"
    expect report.ast.param to be "n"
    expect contains(report.text, "\"pigeonhole\"") to be no
    expect contains(report.text, "\"forall\"") to be yes
end
