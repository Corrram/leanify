import GapAffineFreeSheaves.Article

namespace GapAffineFreeSheaves.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro R
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,I⟩
  exact Iso.inv_hom_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,M⟩
  exact Iso.hom_inv_id _⟩

end GapAffineFreeSheaves.Proofs
