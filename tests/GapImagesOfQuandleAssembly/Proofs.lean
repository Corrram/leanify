import GapImagesOfQuandleAssembly.Article

namespace GapImagesOfQuandleAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D

  let _ : Shelf D.A := Shelf.mk D.f D.h
  let _ : Rack D.A := Rack.mk D.g D.i D.k
  let _ : Quandle D.A := Quandle.mk D.l
  change Rack.invAct D.y D.y = D.y
  exact Quandle.fix_inv⟩

end GapImagesOfQuandleAssembly.Proofs
