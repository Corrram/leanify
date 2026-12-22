import GapImagesOfUnitalShelfAssembly.Article

namespace GapImagesOfUnitalShelfAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.u
  let _ : Shelf D.A := Shelf.mk D.f D.h
  let _ : UnitalShelf D.A := UnitalShelf.mk D.i D.k
  change Shelf.act D.y D.y = D.y
  have H := @D.h D.y 1 1
  rw [D.k, D.k] at H
  exact H.symm⟩

end GapImagesOfUnitalShelfAssembly.Proofs
