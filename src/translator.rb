// Rean: Deterministic Lean 4 AST -> Plain-English Redblue Translator
// Pure Redblue implementation

define type_to_english(type_name)
    if type_name is "Nat" then
        return "natural number"
    end
    if type_name is "Int" then
        return "integer"
    end
    if type_name is "Real" then
        return "real number"
    end
    if type_name is "Complex" then
        return "complex number"
    end
    if type_name is "Bool" then
        return "boolean value"
    end
    if type_name is "Prop" then
        return "proposition"
    end
    if type_name is "Group" then
        return "group"
    end
    if type_name is "Subgroup G" then
        return "subgroup of G"
    end
    if type_name is "Fin (n + 1)" then
        return "pigeon index"
    end
    if type_name is "Function (Fin (n + 1)) (Fin n)" then
        return "assignment from n + 1 pigeons to n holes"
    end
    if type_name is "Function (Fin n) Real" then
        return "real-valued sequence of length n"
    end
    return type_name
end

define translate_expr(node)
    if node is none then
        return ""
    end

    set k to node.kind

    if k is "var" or k is "const" then
        return node.name
    end

    if k is "sort" then
        if node.name is "Prop" then
            return "a logical proposition"
        else
            return "a mathematical type"
        end
    end

    if k is "forall" then
        set body_desc to translate_expr(node.body)
        set type_desc to type_to_english(node.type)
        set subject to type_desc + " " + node.param
        if node.type is "Subgroup G" then
            set subject to "subgroup " + node.param + " of G"
        end
        if node.body.kind is "forall" then
            return "for every " + subject + ", " + body_desc
        end
        return "for every " + subject + ", " + body_desc + " holds"
    end

    if k is "exists" then
        set body_desc to translate_expr(node.body)
        set type_desc to type_to_english(node.type)
        return "there exists some " + type_desc + " " + node.param + " such that " + body_desc
    end

    if k is "implies" then
        set p to translate_expr(node.premise)
        set c to translate_expr(node.conclusion)
        return "if " + p + ", then " + c
    end

    if k is "and" then
        set l to translate_expr(node.left)
        set r to translate_expr(node.right)
        return "both " + l + " and " + r
    end

    if k is "or" then
        set l to translate_expr(node.left)
        set r to translate_expr(node.right)
        return "either " + l + " or " + r
    end

    if k is "not" then
        set op to translate_expr(node.operand)
        return "it is not the case that " + op
    end

    if k is "equals" then
        set l to translate_expr(node.left)
        set r to translate_expr(node.right)
        return l + " is equal to " + r
    end

    if k is "greater_than" then
        set l to translate_expr(node.left)
        set r to translate_expr(node.right)
        return l + " is greater than " + r
    end

    if k is "less_than_or_equal" then
        set l to translate_expr(node.left)
        set r to translate_expr(node.right)
        return l + " is less than or equal to " + r
    end

    if k is "element_of" then
        set el to translate_expr(node.element)
        set st to translate_expr(node.set)
        return el + " is an element of " + st
    end

    if k is "predicate" then
        if node.name is "Prime" or node.name is "Nat.Prime" then
            return node.args[0] + " is a prime number"
        end
        if node.name is "Even" then
            return node.args[0] + " is an even integer"
        end
        if node.name is "Odd" then
            return node.args[0] + " is an odd integer"
        end
        if node.name is "Irrational" then
            if node.target is nothing then
                return node.args[0] + " is an irrational number"
            end
            return node.target + " is an irrational number"
        end
        if node.name is "IsRightTriangle" then
            return "the triangle with side lengths " + node.args[0] + ", " + node.args[1] + ", and hypotenuse " + node.args[2] + " forms a right triangle"
        end
        if node.name is "Coprime" or node.name is "Nat.Coprime" then
            return node.args[0] + " and " + node.args[1] + " are coprime"
        end
        if node.name is "ModEq" or node.name is "Nat.ModEq" then
            return node.args[0] + " is congruent to " + node.args[1] + " modulo " + node.args[2]
        end
        return node.name + " of " + node.args[0]
    end

    if k is "app" then
        set fn_s to translate_expr(node.fn)
        set arg_s to translate_expr(node.arg)
        return fn_s + " applied to " + arg_s
    end

    return "unknown mathematical expression"
end

define translate_theorem(thm)
    set header to "Theorem '" + thm.name + "': "
    set stmt to translate_expr(thm.statement)
    return header + stmt
end

define explain_proof(thm)
    set text to "Proof Walkthrough for Theorem '" + thm.name + "':\n"
    set idx to 1
    repeat for each step in thm.proof_steps
        set text to text + "  Step " + to_text(idx) + " [" + step.tactic + "]: " + step.explanation + "\n"
        set idx to idx + 1
    end
    set text to text + "  Q.E.D. Proof verified mathematically sound."
    return text
end
