// Tests for Plain-English translation

test "translate euclid prime theorem to plain english"
    import Rean as rean
    import EuclidPrimes as euclid

    set thm to euclid.get_theorem()
    set translation to rean.translate_theorem(thm)

    // Check that natural language translation contains essential clauses
    expect translation to be "Theorem 'infinitude_of_primes': for every natural number n, there exists some natural number p such that both p is a prime number and p is greater than n holds"
end

test "translate pythagoras theorem to plain english"
    import Rean as rean
    import Pythagoras as pyth

    set thm to pyth.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'pythagoras': if the triangle with side lengths a, b, and hypotenuse c forms a right triangle, then a^2 + b^2 is equal to c^2"
end

test "translate irrationality of sqrt two to plain english"
    import Rean as rean
    import Sqrt2Irrational as sqrt2

    set thm to sqrt2.get_theorem()
    set translation to rean.translate_theorem(thm)

    expect translation to be "Theorem 'irrational_sqrt_two': Real.sqrt 2 is an irrational number"
end

test "proof explanation produces readable step walkthrough"
    import Rean as rean
    import EuclidPrimes as euclid

    set thm to euclid.get_theorem()
    set walk to rean.explain_proof(thm)

    expect contains(walk, "Step 1") to be yes
    expect contains(walk, "Q.E.D.") to be yes
end
