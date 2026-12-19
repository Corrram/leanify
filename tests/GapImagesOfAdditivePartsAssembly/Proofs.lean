import GapImagesOfAdditivePartsAssembly.Article

namespace GapImagesOfAdditivePartsAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.o
  change 0 ≤ D.f D.y ∧ 0 ≤ D.g D.y
  rw [D.h, D.k]
  exact ⟨le_sup_right, le_sup_right⟩⟩

end GapImagesOfAdditivePartsAssembly.Proofs
