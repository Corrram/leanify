import GapHahnSeriesRepresentations.Article

namespace GapHahnSeriesRepresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro f
  exact ⟨HahnSeries.iterateEquiv.symm_apply_apply f,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro f
  exact HahnSeries.addOppositeEquiv.symm_apply_apply f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨f,h⟩
  rfl⟩

end GapHahnSeriesRepresentations.Proofs
