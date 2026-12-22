import GapImagesOfCommIdempotentAssembly.Article

namespace GapImagesOfCommIdempotentAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.s
  let _ := D.b
  let _ : IdemCommSemiring D.A := IdemCommSemiring.mk D.h
  change (D.y + D.z) + D.z = D.y + D.z
  rw [add_assoc, D.h D.z D.z, sup_idem]⟩

end GapImagesOfCommIdempotentAssembly.Proofs
