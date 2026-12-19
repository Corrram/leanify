import GapImagesOfQuaternionConstruction.Article

namespace GapImagesOfQuaternionConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  change D.i * D.j + D.j * D.i = _
  rw [D.m, D.n, add_comm, sub_add_cancel]⟩

end GapImagesOfQuaternionConstruction.Proofs
