import GapLocalizingPresentations.Article

namespace GapLocalizingPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ r
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ r
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ r
  exact (Algebra.SubmersivePresentation.localizationAway (Localization.Away r) r).jacobian_isUnit⟩

end GapLocalizingPresentations.Proofs
