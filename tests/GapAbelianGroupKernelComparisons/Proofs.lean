import GapAbelianGroupKernelComparisons.Article

namespace GapAbelianGroupKernelComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,H,f⟩
  exact (AddCommGrpCat.kernelIsoKer f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,H,f⟩
  exact (AddCommGrpCat.imageIsoRange f).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,H,f⟩
  exact (AddCommGrpCat.cokernelIsoQuotient f).hom_inv_id⟩

end GapAbelianGroupKernelComparisons.Proofs
