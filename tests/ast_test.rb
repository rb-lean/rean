// Tests for Rean AST node creation & composition

test "ast constructors generate valid record nodes"
    import Rean as rean

    set v to rean.make_var("x")
    expect v.kind to be "var"
    expect v.name to be "x"

    set s to rean.make_sort("Prop")
    expect s.kind to be "sort"
    expect s.name to be "Prop"

    set fa to rean.make_forall("n", "Nat", v)
    expect fa.kind to be "forall"
    expect fa.param to be "n"
    expect fa.type to be "Nat"

    set ex to rean.make_exists("p", "Nat", v)
    expect ex.kind to be "exists"
    expect ex.param to be "p"

    set eq to rean.make_equals(v, v)
    expect eq.kind to be "equals"
end

test "ast predicate constructor preserves its target"
    import Rean as rean

    set irr to rean.make_predicate("Irrational", "Real.sqrt 2")
    expect irr.kind to be "predicate"
    expect irr.name to be "Irrational"
    expect irr.target to be "Real.sqrt 2"
end
