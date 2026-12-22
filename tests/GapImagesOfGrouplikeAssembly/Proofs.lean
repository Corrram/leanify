import GapImagesOfGrouplikeAssembly.Article

namespace GapImagesOfGrouplikeAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  let _ := D.s
  exact D.h.counit_eq_one⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  let _ := D.s
  exact D.h.comul_eq_tmul_self⟩

end GapImagesOfGrouplikeAssembly.Proofs
