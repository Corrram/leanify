import GapCocycleShiftTransport.Article

namespace GapCocycleShiftTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  exact congrArg (fun z : CochainComplex.HomComplex.Cocycle x.1.1 x.1.2.1 x.1.2.2.1 => (⟨x.1.1,x.1.2.1,x.1.2.2.1,z⟩ : Leanify.Types.HomogeneousComplexCocycle C)) ((CochainComplex.HomComplex.Cocycle.leftShiftAddEquiv x.1.2.2.1 x.2 (x.1.2.2.1 + x.2) rfl).symm_apply_apply x.1.2.2.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ x
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ x
  exact congrArg (fun z : CochainComplex.HomComplex.Cocycle x.1.1 x.1.2.1 x.1.2.2.1 => (⟨x.1.1,x.1.2.1,x.1.2.2.1,z⟩ : Leanify.Types.HomogeneousComplexCocycle C)) ((CochainComplex.HomComplex.Cocycle.rightShiftAddEquiv x.1.2.2.1 x.2 (x.1.2.2.1 - x.2) (sub_add_cancel x.1.2.2.1 x.2)).symm_apply_apply x.1.2.2.2)⟩

end GapCocycleShiftTransport.Proofs
