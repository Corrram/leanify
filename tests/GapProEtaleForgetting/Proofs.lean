import GapProEtaleForgetting.Article

namespace GapProEtaleForgetting.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,X,Y,f⟩
  exact (Scheme.ProEt.forgetFullyFaithful S).preimage_map f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,h,X⟩
  have := h.down
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro S
  rfl⟩

end GapProEtaleForgetting.Proofs
