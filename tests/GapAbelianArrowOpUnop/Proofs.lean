import GapAbelianArrowOpUnop.Article

namespace GapAbelianArrowOpUnop.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,f⟩
  exact (kernelOpUnop f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,f⟩
  exact (cokernelOpUnop f).inv_hom_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,X,Y,f⟩
  exact (imageOpUnop f).hom_inv_id⟩

end GapAbelianArrowOpUnop.Proofs
