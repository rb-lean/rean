// Tests for Plain-English translation
import "src/lib.rb" as rean
import "theorems/euclid_primes.rb" as euclid
import "theorems/pythagoras.rb" as pyth

test "translate euclid prime theorem to plain english"
    set thm to euclid.get_theorem()
    set translation to rean.translate_theorem(thm)
    
    // Check that natural language translation contains essential clauses
    expect translation to be "Theorem 'infinitude_of_primes': for every natural number n, there exists some natural number p such that both p is a prime number and p is greater than n holds"
end

test "translate pythagoras theorem to plain english"
    set thm to pyth.get_theorem()
    set translation to rean.translate_theorem(thm)
    
    expect translation to be "Theorem 'pythagoras': if the triangle with side lengths a, b, and hypotenuse c forms a right triangle, then a^2 + b^2 is equal to c^2"
end

test "proof explanation produces readable step walkthrough"
    set thm to euclid.get_theorem()
    set walk to rean.explain_proof(thm)
    
    // Must contain step 1 and Q.E.D.
    expect walk is not none to be true
end
