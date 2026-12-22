import GapKernelArrowComparisons.Article

namespace GapKernelArrowComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,z,X,Y,f,g,a,d,h,k,e⟩
  exact (KernelFork.mapIsoOfIsLimit h k e).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,z,X,Y,f,g,a,d,h,k,e⟩
  exact (CokernelCofork.mapIsoOfIsColimit h k e).inv_hom_id⟩

end GapKernelArrowComparisons.Proofs
