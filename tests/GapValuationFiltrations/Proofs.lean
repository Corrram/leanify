import GapValuationFiltrations.Article

namespace GapValuationFiltrations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ G _ v r
  exact (v.leSubmodule r).zero_mem⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ G _ v r
  exact ⟨0,(v.leIdeal r).zero_mem,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ G _ v t _
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ G _ v t _ h
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    change t.1 x < (t.2 : G) at hx
    have hx1 : t.1 x ≤ 1 := by rw [h] at hx; exact le_of_lt hx
    exact ⟨⟨x,hx1⟩,hx,rfl⟩⟩

end GapValuationFiltrations.Proofs
