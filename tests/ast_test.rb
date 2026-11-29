// Tests for Rean AST node creation & composition
import "src/lib.rb" as rean

test "ast constructors generate valid record nodes"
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
