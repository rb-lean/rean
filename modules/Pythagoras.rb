// Canonical Theorem: Pythagorean Theorem in Euclidean Geometry
// Formal Lean 4 representation:
// theorem pythagoras (a b c : Real) (h : IsRightTriangle a b c) : a^2 + b^2 = c^2

module Pythagoras
    to get_theorem()
        set a2_plus_b2 to { kind: "var", name: "a^2 + b^2" }
        set c2 to { kind: "var", name: "c^2" }
        
        set right_tri to { kind: "predicate", name: "IsRightTriangle", a: "a", b: "b", c: "c" }
        set eq_stmt to { kind: "equals", left: a2_plus_b2, right: c2 }
        set thm_stmt to { kind: "implies", premise: right_tri, conclusion: eq_stmt }
        
        set steps to [ { kind: "tactic_step", tactic: "intro h", explanation: "Assume triangle with sides a, b and hypotenuse c is a right triangle." }, { kind: "tactic_step", tactic: "apply EuclideanGeometry.inner_product_decomp", explanation: "Decompose vectors along orthogonal Cartesian axes." }, { kind: "tactic_step", tactic: "ring", explanation: "Simplify polynomial algebraic identity to establish a^2 + b^2 = c^2." } ]
        
        give back { kind: "theorem", name: "pythagoras", params: ["a : Real", "b : Real", "c : Real"], statement: thm_stmt, proof_steps: steps }
    end

    export all
end
