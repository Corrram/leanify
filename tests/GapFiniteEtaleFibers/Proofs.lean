import GapFiniteEtaleFibers.Article

namespace GapFiniteEtaleFibers.Proofs
open Leanify.Types CategoryTheory CommAlgCat

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,⟨h⟩,A⟩
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,⟨h⟩,A⟩
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,⟨h⟩,A⟩
  exact Iso.hom_inv_id _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨K,k,⟨h⟩,A⟩
  rfl⟩

end GapFiniteEtaleFibers.Proofs
