import GapImagesOfZeroNegationConstruction.Article

namespace GapImagesOfZeroNegationConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.o
  let _ := D.i
  let _ : InvolutiveNeg D.A := InvolutiveNeg.mk D.h
  let _ : NegZeroClass D.A := NegZeroClass.mk D.k
  change -D.y = 0 ↔ D.y = 0
  have hi : Function.Involutive (Neg.neg : D.A → D.A) := D.h
  exact ⟨fun h => hi.injective (h.trans D.k.symm), fun h => h.symm ▸ D.k⟩⟩

end GapImagesOfZeroNegationConstruction.Proofs
