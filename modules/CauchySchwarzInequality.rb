// Canonical Theorem: The Finite-Dimensional Cauchy-Schwarz Inequality
// Formal Lean 4 representation (self-contained core proof):
// theorem cauchy_schwarz_inequality (s : List Nat) (u v : Nat -> Int) :
//     (sum i in s, u i * v i) * (sum i in s, u i * v i)
//       <= (sum i in s, u i * u i) * (sum i in s, v i * v i)
//
// The Lean file is `lean/cauchy_schwarz_inequality.lean`.  The translator
// below turns an explicit list of indices into finite-sum AST nodes.  Every
// index is validated as a nonnegative integer before it is formatted into a
// domain name, so untrusted text can never reach the AST or the prose output.

module CauchySchwarzInequality
    to _max_indices()
        give back 256
    end

    to _max_index_value()
        give back 1000000
    end

    to _is_nat_index(value)
        if not is_number(value) then
            give back no
        end
        if value < 0 then
            give back no
        end
        if value > _max_index_value() then
            give back no
        end
        if not (value is floor(value)) then
            give back no
        end
        give back yes
    end

    to _format_nat_index(value)
        if not _is_nat_index(value) then
            give back ""
        end
        give back to_text(floor(value))
    end

    to _join_values(values)
        if values is nothing then
            give back ""
        end
        if not is_list(values) then
            give back ""
        end
        if length(values) > _max_indices() then
            give back ""
        end
        set out to ""
        set i to 0
        while i < length(values)
            set piece to _format_nat_index(values[i])
            if length(piece) is 0 then
                give back ""
            end
            if i > 0 then
                set out to out + ", "
            end
            set out to out + piece
            set i to i + 1
        end
        give back out
    end

    to _has_duplicate_indices(indices)
        if indices is nothing or not is_list(indices) then
            give back no
        end
        set i to 0
        while i < length(indices)
            set j to i + 1
            while j < length(indices)
                if indices[j] is indices[i] then
                    give back yes
                end
                set j to j + 1
            end
            set i to i + 1
        end
        give back no
    end

    to _index_domain_name(indices)
        if indices is nothing then
            give back "{}"
        end
        if not is_list(indices) then
            give back "{}"
        end
        if length(indices) is 0 then
            give back "{}"
        end
        set joined to _join_values(indices)
        if length(joined) is 0 then
            give back "{}"
        end
        if _has_duplicate_indices(indices) then
            give back "[" + joined + "]"
        end
        give back "{" + joined + "}"
    end

    to make_index_sum(indices, body)
        set domain to { kind: "const", name: _index_domain_name(indices) }
        give back { kind: "finset_sum", binder: "i", domain: domain, body: body }
    end

    to _bounds_error(error)
        give back { ok: no, error: error, lower: 0, upper: 0, indices: [], bounds: [], statement: nothing }
    end

    to _build_error(error)
        give back { ok: no, error: error, length: 0, indices: [], index_bounds: [], bounds: { lower: 0, upper: 0, statement: nothing }, hypotheses: [], sum_u_sq: nothing, sum_v_sq: nothing, dot: nothing, left: nothing, right: nothing, statement: nothing }
    end

    to get_index_bounds(indices)
        if indices is nothing or not is_list(indices) then
            give back _bounds_error("Indices must be a concrete list.")
        end
        if length(indices) > _max_indices() then
            give back _bounds_error("Indices must contain at most " + to_text(_max_indices()) + " entries.")
        end
        set n to length(indices)
        set i to 0
        while i < n
            if not _is_nat_index(indices[i]) then
                give back _bounds_error("Index at position " + to_text(i + 1) + " must be a nonnegative integer no larger than " + to_text(_max_index_value()) + ".")
            end
            set i to i + 1
        end
        set lower to 0
        set upper to 0
        if n > 0 then
            set lower to floor(indices[0])
            set upper to floor(indices[0])
            set i to 1
            while i < n
                set value to floor(indices[i])
                if value < lower then
                    set lower to value
                end
                if value > upper then
                    set upper to value
                end
                set i to i + 1
            end
        end
        set bounds to []
        set i to 0
        while i < n
            set value to floor(indices[i])
            set bounds to push(bounds, { index: value, lower: 0, upper: upper, valid: yes })
            set i to i + 1
        end
        set membership to { kind: "element_of", element: { kind: "var", name: "i" }, set_expr: { kind: "const", name: _index_domain_name(indices) } }
        set statement to { kind: "forall", param: "i", type: "Nat", body: membership }
        give back { ok: yes, error: "", lower: lower, upper: upper, indices: indices, bounds: bounds, statement: statement }
    end

    to build_finite_sums(indices)
        set bound_info to get_index_bounds(indices)
        if not bound_info.ok then
            give back _build_error(bound_info.error)
        end

        set domain_name to _index_domain_name(indices)

        set u_sq to make_index_sum(indices, { kind: "pow", base: { kind: "var", name: "u i" }, exponent: { kind: "const", name: "2" } })
        set v_sq to make_index_sum(indices, { kind: "pow", base: { kind: "var", name: "v i" }, exponent: { kind: "const", name: "2" } })
        set dot_sum to make_index_sum(indices, { kind: "var", name: "u i * v i" })

        set left to { kind: "pow", base: dot_sum, exponent: { kind: "const", name: "2" } }
        set right to { kind: "var", name: "(" + domain_name + " sum of u i ^ 2) * (" + domain_name + " sum of v i ^ 2)" }
        set inequality to { kind: "less_than_or_equal", left: left, right: right }

        set hypotheses to [ { kind: "finset_sum", binder: "i", domain: { kind: "const", name: domain_name }, body: { kind: "pow", base: { kind: "var", name: "u i" }, exponent: { kind: "const", name: "2" } } }, { kind: "finset_sum", binder: "i", domain: { kind: "const", name: domain_name }, body: { kind: "pow", base: { kind: "var", name: "v i" }, exponent: { kind: "const", name: "2" } } }, { kind: "finset_sum", binder: "i", domain: { kind: "const", name: domain_name }, body: { kind: "var", name: "u i * v i" } } ]

        give back {
            ok: yes,
            error: "",
            length: length(indices),
            indices: indices,
            index_bounds: bound_info.bounds,
            bounds: { lower: bound_info.lower, upper: bound_info.upper, statement: bound_info.statement },
            hypotheses: hypotheses,
            sum_u_sq: u_sq,
            sum_v_sq: v_sq,
            dot: dot_sum,
            left: left,
            right: right,
            statement: inequality
        }
    end

    to build_finite_sum_hypotheses(indices)
        give back build_finite_sums(indices)
    end

    to get_theorem()
        set s_domain to { kind: "var", name: "s" }
        set dot_sum to { kind: "finset_sum", binder: "i", domain: s_domain, body: { kind: "var", name: "u i * v i" } }
        set left to { kind: "pow", base: dot_sum, exponent: { kind: "const", name: "2" } }
        set right to { kind: "var", name: "(sum over i in s of u i ^ 2) * (sum over i in s of v i ^ 2)" }
        set inequality to { kind: "less_than_or_equal", left: left, right: right }
        set statement to { kind: "forall", param: "s", type: "List Nat", body: { kind: "forall", param: "u", type: "Function Nat Int", body: { kind: "forall", param: "v", type: "Function Nat Int", body: inequality } } }

        set steps to [ { kind: "tactic_step", tactic: "intro s u v", explanation: "Fix an explicit finite index list s and integer-valued vectors u and v over those indices." }, { kind: "tactic_step", tactic: "let B := sumSq s v; let C := dot s u v; let A := sumSq s u", explanation: "Name the right-square sum B, the inner product C, and the left-square sum A so the discriminant identity can be assembled." }, { kind: "tactic_step", tactic: "have hdiff : 0 <= weightedSq s u v B C := weightedSq_nonneg s u v B C", explanation: "The weighted sum of squared residuals is a sum of squares and therefore nonnegative." }, { kind: "tactic_step", tactic: "have hid : weightedSq s u v B C = B * (B * A - C * C) := weightedSq_identity s u v", explanation: "Expanding the weighted squares gives the discriminant identity B * (B * A - C * C)." }, { kind: "tactic_step", tactic: "by_cases hB : B = 0", explanation: "If B is zero every right coordinate is zero, so C is zero and both sides vanish; otherwise B is positive and the nonnegative product B * (B * A - C * C) divides to C * C <= A * B." }, { kind: "tactic_step", tactic: "omega", explanation: "Close the remaining integer arithmetic in each case." } ]

        give back { kind: "theorem", name: "cauchy_schwarz_inequality", params: ["s : List Nat", "u : Function Nat Int", "v : Function Nat Int"], statement: statement, proof_steps: steps }
    end

    to get_statement()
        give back get_theorem().statement
    end

    to verify_roundtrip()
        set statement to get_theorem().statement
        set before_text to json.stringify(statement)
        set restored to json.parse(before_text)
        set after_text to json.stringify(restored)
        if before_text is after_text then
            give back { ok: yes, reason: "AST round-trip preserved the complete node structure.", ast: restored, text: before_text }
        end
        give back { ok: no, reason: "AST round-trip altered the serialized node structure.", ast: restored, text: before_text }
    end

    export all
end
