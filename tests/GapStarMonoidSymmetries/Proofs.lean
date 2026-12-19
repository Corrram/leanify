import GapStarMonoidSymmetries.Article

namespace GapStarMonoidSymmetries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ _ f
  apply StarMulEquiv.ext
  intro x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ _ f
  apply StarMulEquiv.ext
  intro x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ _ f
  apply StarMulEquiv.ext
  intro x
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ _ f
  rfl⟩

end GapStarMonoidSymmetries.Proofs
