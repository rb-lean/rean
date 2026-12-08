import Rean as rean
import NicomachusSumCubes as nicomachus

set cf to nicomachus.get_closed_form()
say rean.translate(cf)
say to_text(cf.right.right.kind)
say to_text(length(nicomachus.get_lemmas()))

set base to nicomachus.get_theorem()
set bad to { kind: "theorem", name: "bad", params: ["m : Nat"], statement: base.statement, proof_steps: base.proof_steps }
say rean.audit(bad).reason
set bad2 to { kind: "theorem", name: "bad2", params: base.params, statement: base.statement, proof_steps: [ { kind: "tactic_step", tactic: "native_decide", explanation: "x" } ] }
say rean.audit(bad2).reason

set big to "x"
set k to 0
while k < 17
    set big to big + big
    set k to k + 1
end
set walk_thm to { kind: "theorem", name: "big", params: base.params, statement: base.statement, proof_steps: [ { kind: "tactic_step", tactic: big, explanation: "x" } ] }
set walk to rean.explain_proof(walk_thm)
say to_text(length(walk))
say to_text(contains(walk, "truncated"))

set deep to { kind: "var", name: "x" }
set di to 0
while di < 300
    set deep to { kind: "not", operand: deep }
    set di to di + 1
end
set dj to rean.serialize_ast(deep)
say to_text(length(dj))
say dj
set drt to rean.roundtrip_ast(deep)
say drt.error

set alm to rean.translate({ kind: "var", name: "x\u061Cy" })
say to_text(contains(alm, "\u061C"))
set mvs to rean.translate({ kind: "var", name: "x\u180Ey" })
say to_text(contains(mvs, "\u180E"))
set tag to json.parse("\"\\uDB40\\uDC41\"")
set tagtext to rean.translate({ kind: "var", name: "x" + tag + "y" })
say to_text(contains(tagtext, tag))
