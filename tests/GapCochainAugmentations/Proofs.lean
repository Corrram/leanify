import GapCochainAugmentations.Article

namespace GapCochainAugmentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X⟩
  intro Y f
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X⟩
  simp [CochainComplex.toTruncate]
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, X⟩
  exact (CochainComplex.augmentTruncate X).hom_inv_id⟩

end GapCochainAugmentations.Proofs
