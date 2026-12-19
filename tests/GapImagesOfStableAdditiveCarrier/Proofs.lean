import GapImagesOfStableAdditiveCarrier.Article

namespace GapImagesOfStableAdditiveCarrier.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  intro a b hy hz
  exact D.S.add_mem (D.h a hy) (D.h b hz)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  rfl⟩

end GapImagesOfStableAdditiveCarrier.Proofs
