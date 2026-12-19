import GapRelationSeriesLengths.Article

namespace GapRelationSeriesLengths.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,r,P⟩
  intro i
  change i.val + (P.length - i.val) = P.length
  omega⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,r,P⟩
  intro h
  change P.length - 1 + 1 = P.length
  omega⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,r,P⟩
  intro s h f
  exact ⟨rfl,rfl⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A,r,P⟩
  constructor
  · intro h
    exact RelSeries.length_le_length_longestOf r P
  · intro h n
    exact RelSeries.length_withLength r n⟩

end GapRelationSeriesLengths.Proofs
