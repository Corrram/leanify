import GapClassicalLieForms.Article

namespace GapClassicalLieForms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A h
  change A.2 = LieAlgebra.Orthogonal.JD (Fin A.1) R at h
  dsimp only
  rw [h]
  exact LieAlgebra.Orthogonal.jd_transform (Fin A.1) R⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A h
  exact (mem_skewAdjointMatricesSubmodule _ _).mp h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A h
  exact (mem_skewAdjointMatricesSubmodule _ _).mp h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ A h
  exact (mem_skewAdjointMatricesSubmodule _ _).mp h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ A h
  change A.2 = LieAlgebra.Orthogonal.JB (Fin A.1) R at h
  dsimp only
  rw [h]
  exact LieAlgebra.Orthogonal.jb_transform (Fin A.1) R⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ A h
  exact (mem_skewAdjointMatricesSubmodule _ _).mp h⟩

end GapClassicalLieForms.Proofs
