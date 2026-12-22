import GapImagesOfMultipleConstruction.Article

namespace GapImagesOfMultipleConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.u
  let _ : NSMul D.A := NSMul.mk D.p
  let _ : AddMonoid D.A := AddMonoid.mk D.h D.i D.k D.l D.t
  let _ : AddCommMonoid D.A := AddCommMonoid.mk D.c
  change D.n • (D.y + D.z) = D.n • D.y + D.n • D.z
  exact nsmul_add _ _ _⟩

end GapImagesOfMultipleConstruction.Proofs
