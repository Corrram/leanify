import GapImagesOfIdempotentAssembly.Article

namespace GapImagesOfIdempotentAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.s
  let _ := D.b
  let _ : IdemSemiring D.A := IdemSemiring.mk D.h
  change (D.y + D.z) + D.z = D.y + D.z
  rw [add_assoc, D.h D.z D.z, sup_idem]⟩

end GapImagesOfIdempotentAssembly.Proofs
