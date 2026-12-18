import GapPresentationCounts.Article

namespace GapPresentationCounts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ _ Y _ _ f
  exact map_top f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ _ Y _ _ f
  exact map_bot f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d
  exact Nat.cast_nonneg _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ d
  exact Nat.cast_nonneg _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ L _ _ _ w
  exact w.genWeightSpace_ne_bot⟩

end GapPresentationCounts.Proofs
