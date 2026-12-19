import GapImagesOfMultiplicativePartsAssembly.Article

namespace GapImagesOfMultiplicativePartsAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.o
  change 1 ≤ D.f D.y ∧ 1 ≤ D.g D.y
  rw [D.h, D.k]
  exact ⟨le_sup_right, le_sup_right⟩⟩

end GapImagesOfMultiplicativePartsAssembly.Proofs
