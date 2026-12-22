import GapAbelianGroupKernelCones.Article

namespace GapAbelianGroupKernelCones.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,H,f⟩
  exact (AddCommGrpCat.kernelCone f).condition⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,H,f⟩
  exact (AddCommGrpCat.cokernelCocone f).condition⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,H,f⟩
  exact AddCommGrpCat.image.fac f⟩

end GapAbelianGroupKernelCones.Proofs
