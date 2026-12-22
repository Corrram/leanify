import GapImagesOfSemiringConstruction.Article

namespace GapImagesOfSemiringConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.m
  let _ := D.n
  let _ : Semiring D.A := Semiring.mk D.h D.k D.i D.j D.t D.l
  let _ : CommSemiring D.A := CommSemiring.mk D.c
  change (D.y + D.z) ^ 2 = D.y ^ 2 + 2 * D.y * D.z + D.z ^ 2
  exact add_sq _ _⟩

end GapImagesOfSemiringConstruction.Proofs
