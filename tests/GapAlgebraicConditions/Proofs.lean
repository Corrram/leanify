import GapAlgebraicConditions.Article

namespace GapAlgebraicConditions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d s _ u _ h
  subst u
  intro a b h k
  let _ := s.1.ringA
  let _ := s.1.lieL
  let _ := s.1.modL
  let _ := s.1.action
  let _ := s.1.algA
  let _ := s.1.algL
  exact s.2.lie_mem' h k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d n h
  rw [h]
  exact Nat.cast_nonneg _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d x hk
  obtain ⟨h, k⟩ := hk
  obtain ⟨P, hall, hout⟩ := h
  subst x
  intro hx
  exact hout (Set.singleton_subset_iff.mpr (hall hx))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ M f h
  subst f
  intro S _ _
  exact Function.injective_id⟩

end GapAlgebraicConditions.Proofs
