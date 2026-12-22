import GapFiniteEtaleObjects.Article

namespace GapFiniteEtaleObjects.Proofs
open Leanify.Types CategoryTheory CommAlgCat

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,⟨h⟩,⟨g⟩,x⟩
  exact ⟨h,g,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,⟨h⟩,⟨g⟩,f⟩
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,A⟩
  exact Iso.hom_inv_id _⟩

end GapFiniteEtaleObjects.Proofs
