import GapImagesOfAdditiveDistribution.Article

namespace GapImagesOfAdditiveDistribution.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.g
  let _ := D.a
  let _ := D.m
  let _ : AddDistribAddAction D.G D.A := AddDistribAddAction.mk D.h D.k
  change D.u +ᵥ ((D.y + D.z) + 0) = (D.u +ᵥ D.y) + (D.u +ᵥ D.z)
  rw [add_zero, AddDistribAddAction.vadd_add]⟩

end GapImagesOfAdditiveDistribution.Proofs
