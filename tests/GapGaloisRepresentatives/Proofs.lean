import GapGaloisRepresentatives.Article

namespace GapGaloisRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ Y _ g u _
  exact u.1.2.2.choice_eq _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ Y _ g u _
  exact u.1.2.2.choice_eq _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ C _ _ _ f
  exact f.symm.toLinearEquiv.bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ X M s _ x y h
  exact s.2.mulEquiv.injective (eq_of_heq (Sigma.mk.inj h).2)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X t n h
  rw [h]
  exact Nat.cast_nonneg _⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X t n h
  rw [h]
  exact Nat.cast_nonneg _⟩

end GapGaloisRepresentatives.Proofs
