import GapRelationSeriesInsertions.Article

namespace GapRelationSeriesInsertions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,r,P⟩
  exact ⟨RelSeries.Equiv.symm_apply_apply P, RelSeries.Equiv.symm_apply_apply P⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,r,P⟩
  intro i x h k
  rfl⟩

end GapRelationSeriesInsertions.Proofs
