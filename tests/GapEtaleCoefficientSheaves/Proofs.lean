import GapEtaleCoefficientSheaves.Article

namespace GapEtaleCoefficientSheaves.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,h,p,hp⟩
  have := h.down
  have : Fact p.Prime := ⟨hp⟩
  exact X.isZero_ellAdicSheaf_of_isEmpty p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨T,X⟩
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X
  exact Iso.inv_hom_id _⟩

end GapEtaleCoefficientSheaves.Proofs
