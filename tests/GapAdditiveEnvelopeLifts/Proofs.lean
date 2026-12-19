import GapAdditiveEnvelopeLifts.Article

namespace GapAdditiveEnvelopeLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,F,⟨z⟩⟩
  exact (Mat_.embeddingLiftIso F).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨h⟩,F,⟨t⟩,L,⟨z⟩,α⟩
  exact (Mat_.liftUnique F L α).inv_hom_id⟩

end GapAdditiveEnvelopeLifts.Proofs
