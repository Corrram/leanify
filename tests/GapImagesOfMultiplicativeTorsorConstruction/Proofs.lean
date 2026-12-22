import GapImagesOfMultiplicativeTorsorConstruction.Article

namespace GapImagesOfMultiplicativeTorsorConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.g
  let _ := D.m
  let _ := D.n
  let _ : SDiv D.G D.A := SDiv.mk D.d
  let _ : Torsor D.G D.A := Torsor.mk D.i D.j
  change (D.p /ₛ D.q) * (D.q /ₛ D.r) = D.p /ₛ D.r
  exact sdiv_mul_sdiv_cancel _ _ _⟩

end GapImagesOfMultiplicativeTorsorConstruction.Proofs
