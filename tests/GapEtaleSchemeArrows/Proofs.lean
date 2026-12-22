import GapEtaleSchemeArrows.Article

namespace GapEtaleSchemeArrows.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,h⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,X,Y,f⟩
  exact (Scheme.Etale.forgetFullyFaithful S).preimage_map f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨S,X⟩
  rfl⟩

end GapEtaleSchemeArrows.Proofs
