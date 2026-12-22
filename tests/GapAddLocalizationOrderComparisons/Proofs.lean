import GapAddLocalizationOrderComparisons.Article

namespace GapAddLocalizationOrderComparisons.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨M,a,b,⟨u⟩,S,d,x,y⟩
  exact (AddLocalization.mkOrderEmbedding d).le_iff_le⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨M,a,S,x⟩
  exact (AddLocalization.r' S).refl x⟩

end GapAddLocalizationOrderComparisons.Proofs
