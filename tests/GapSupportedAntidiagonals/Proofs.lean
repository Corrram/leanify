import GapSupportedAntidiagonals.Article

namespace GapSupportedAntidiagonals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I x
  let _ := Classical.decEq I
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : AmbientSupportEntry I)) ((Finset.finsuppAntidiagEquivSubtype x.1 x.2.1).symm_apply_apply x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro I x
  let _ := Classical.decEq I
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : AmbientSupportEntry I)) ((Finset.finsuppAntidiagEquiv x.1 x.2.1).symm_apply_apply x.2.2)⟩

end GapSupportedAntidiagonals.Proofs
