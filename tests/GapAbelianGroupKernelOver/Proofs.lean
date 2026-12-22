import GapAbelianGroupKernelOver.Article

namespace GapAbelianGroupKernelOver.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,H,f⟩
  exact (AddCommGrpCat.kernelIsoKerOver f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro G
  exact AddCommGrpCat.prop_isFinite_iff G⟩

end GapAbelianGroupKernelOver.Proofs
