import GapFinitelySupportedSums.Article

namespace GapFinitelySupportedSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ x
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : ComponentHomSystem M)) ((Finsupp.liftAddHom (α := x.1) (M := x.2.1) (N := M)).symm_apply_apply x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ x
  let _ := x.2.1
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : SingletonSupportVector M)) ((Finsupp.uniqueAddEquiv (M := M) (default : x.1)).symm_apply_apply x.2.2)⟩

end GapFinitelySupportedSums.Proofs
