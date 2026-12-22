import GapFiniteEulerSums.Article

namespace GapFiniteEulerSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, c, e, i, j, ⟨h⟩⟩
  exact e.χ_next h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K, k, I, c, e, X, s, ⟨d⟩, ⟨h⟩⟩
  exact ⟨rfl, GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset c _ s h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K, k, I, c, e, X, s, ⟨d⟩, ⟨h⟩⟩
  exact ⟨rfl, GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset c _ s h⟩⟩

end GapFiniteEulerSums.Proofs
