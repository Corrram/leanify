import GapFiniteCarrierData.Article

namespace GapFiniteCarrierData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X x _ rfl
  exact congrArg (Sigma.mk X) (one_mul (1 : X))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X s _
  exact ⟨_,OmegaCompletePartialOrder.le_ωSup s.2⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X
  exact Nat.cast_pos.mpr Nat.card_pos⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X
  exact Nat.cast_pos.mpr Nat.card_pos⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X
  exact Nat.cast_nonneg _⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X
  exact Nat.cast_nonneg _⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X
  exact Nat.cast_nonneg _⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X
  exact Nat.cast_nonneg _⟩

end GapFiniteCarrierData.Proofs
