import GapFiniteModuleIsomorphisms.Article

namespace GapFiniteModuleIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ e
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ e
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ e
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ e x _
  let d := x.1
  exact congrArg (fun y => (⟨d,x.2.1,y⟩ : FGSourceLeftMap R)) ((LinearEquiv.congrLeft (M := ↥x.2.1) R d.2.2).symm_apply_apply x.2.2)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ e x _
  let d := x.1
  exact congrArg (fun y => (⟨d,x.2.1,y⟩ : FGSourceRightMap R)) ((LinearEquiv.congrRight (M := ↥x.2.1) d.2.2).symm_apply_apply x.2.2)⟩

end GapFiniteModuleIsomorphisms.Proofs
