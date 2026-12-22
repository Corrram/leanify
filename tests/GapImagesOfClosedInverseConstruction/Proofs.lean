import GapImagesOfClosedInverseConstruction.Article

namespace GapImagesOfClosedInverseConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.o
  let _ := D.i
  let _ : InvolutiveInv D.A := InvolutiveInv.mk D.h
  let _ : InvOneClass D.A := InvOneClass.mk D.k
  change D.y⁻¹ = 1 ↔ D.y = 1
  have hi : Function.Involutive (Inv.inv : D.A → D.A) := D.h
  exact ⟨fun h => hi.injective (h.trans D.k.symm), fun h => h.symm ▸ D.k⟩⟩

end GapImagesOfClosedInverseConstruction.Proofs
