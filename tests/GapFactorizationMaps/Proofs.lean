import GapFactorizationMaps.Article

namespace GapFactorizationMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d x _
  simp only [Equiv.symm_apply_apply]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d x _
  simp only [Equiv.apply_symm_apply]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d x _
  simp only [Equiv.symm_apply_apply]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ d x _
  simp only [Equiv.apply_symm_apply]⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ d x _
  exact x.2.2.property.2⟩

end GapFactorizationMaps.Proofs
