import GapEquidecompositionWitnesses.Article

namespace GapEquidecompositionWitnesses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  let := x.1.1.group; let := x.1.1.action
  let h : ∃ g ∈ Equidecomp.witness x.1.2, x.1.2 x.2.val = g • x.2.val := Equidecomp.isDecompOn x.1.2 x.2.val x.2.property; exact congrArg (fun y : x.1.1.X => (⟨x.1.1,{y}⟩ : Leanify.Types.ActionRegion)) (Classical.choose_spec h).2⟩

end GapEquidecompositionWitnesses.Proofs
