import GapImagesOfCommutativeSubtractionAssembly.Article

namespace GapImagesOfCommutativeSubtractionAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ : SubtractionMonoid D.A := SubtractionMonoid.mk D.i D.h D.k
  let _ : SubtractionCommMonoid D.A := SubtractionCommMonoid.mk D.c
  change -(D.y + D.z) = -D.y + -D.z
  rw [D.h, add_comm]⟩

end GapImagesOfCommutativeSubtractionAssembly.Proofs
