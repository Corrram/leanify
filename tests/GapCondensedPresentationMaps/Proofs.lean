import GapCondensedPresentationMaps.Article

namespace GapCondensedPresentationMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro S
  exact ((Profinite.effectiveEpi_tfae _).out 1 3).mp (Condensed.StoneanProfinite.stoneanToProfiniteEffectivePresentation S).effectiveEpi⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  exact Condensed.ulift.preimage_map _⟩

end GapCondensedPresentationMaps.Proofs
