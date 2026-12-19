import GapModuleActions.Article

namespace GapModuleActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ R _ d x h
  exact congrArg ModuleActionRep h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ R _ d x h g e
  let _ := x.1.2.val
  let _ := x.1.2.property
  exact (congrArg (Representation.ofDistribMulAction R G x.1.1 g) e).trans (map_zero _)⟩

end GapModuleActions.Proofs
