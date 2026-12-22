import GapImagesOfAdditiveTorsorConstruction.Article

namespace GapImagesOfAdditiveTorsorConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.g
  let _ := D.n
  let _ : VAdd D.G D.A := VAdd.mk D.f
  let _ : AddSemigroupAction D.G D.A := AddSemigroupAction.mk D.h
  let _ : AddAction D.G D.A := AddAction.mk D.k
  let _ : VSub D.G D.A := VSub.mk D.d
  let _ : AddTorsor D.G D.A := AddTorsor.mk D.i D.j
  change (D.p -ᵥ D.q) + (D.q -ᵥ D.r) = D.p -ᵥ D.r
  exact vsub_add_vsub_cancel _ _ _⟩

end GapImagesOfAdditiveTorsorConstruction.Proofs
