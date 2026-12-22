import GapImagesOfAlternatingAssembly.Article

namespace GapImagesOfAlternatingAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  exact D.j (fun _ => D.y) D.i D.l rfl D.d⟩

end GapImagesOfAlternatingAssembly.Proofs
