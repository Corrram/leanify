import GapQuotientSequenceData.Article

namespace GapQuotientSequenceData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X x s rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X x t
  exact Subsingleton.elim _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ S
  exact Set.union_self S.down⟩

end GapQuotientSequenceData.Proofs
