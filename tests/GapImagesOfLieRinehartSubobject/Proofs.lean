import GapImagesOfLieRinehartSubobject.Article

namespace GapImagesOfLieRinehartSubobject.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.l
  let _ := D.m
  exact D.S.smul_mem D.c (D.h D.y.property D.z.property)⟩

end GapImagesOfLieRinehartSubobject.Proofs
