import GapFiniteOrderData.Article

/-! # Finite chains, extended integers and segment embeddings -/

namespace GapFiniteOrderData.Proofs
open Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro x y ⟨hx, hy⟩
  change ExtendedIntegerFinite (max x y)
  rcases max_choice x y with h | h
  · rw [h]
    exact hx
  · rw [h]
    exact hy⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro n _ i hi
  rw [← hi]
  exact Nat.cast_lt.mpr i.2.toFin.isLt⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro n _ ⟨k, i⟩ _ j _ rfl
  simp [Fin2.rev_involutive i]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro n _ p hp
  rw [← hp]
  exact Nat.cast_le.mpr p.2.length_le⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro x
  exact Subsingleton.elim _ _⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X f
  have h : f = 𝟙 X := Subsingleton.elim _ _
  rw [h]
  exact inferInstanceAs (CategoryTheory.IsIso (𝟙 X))⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro X _ Y _ f ⟨e, rfl⟩
  exact ⟨e.toOrderEmbedding, rfl⟩⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro X _ Y _ f ⟨e, rfl⟩
  exact ⟨e, rfl⟩⟩

end GapFiniteOrderData.Proofs
