import GapImagesOfNonunitalRingImages.Article

namespace GapImagesOfNonunitalRingImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact ⟨D.v,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact ⟨D.v,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D
  rfl⟩

end GapImagesOfNonunitalRingImages.Proofs
