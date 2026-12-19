import GapWittComparisonEquivalences.Article

namespace GapWittComparisonEquivalences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro f
  exact (WittVector.ghostEquiv 2 ℚ).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro f
  exact (WittVector.frobeniusEquiv 2 (ZMod 2)).symm_apply_apply f⟩

end GapWittComparisonEquivalences.Proofs
