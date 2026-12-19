import GapImagesOfActionDistribution.Article

namespace GapImagesOfActionDistribution.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.u
  let _ : SMulZeroClass D.M D.A := SMulZeroClass.mk D.i
  let _ : DistribSMul D.M D.A := DistribSMul.mk D.k
  change D.c • ((D.y + D.z) + 0) = D.c • D.y + D.c • D.z
  rw [smul_add, smul_zero, add_zero, smul_add]⟩

end GapImagesOfActionDistribution.Proofs
