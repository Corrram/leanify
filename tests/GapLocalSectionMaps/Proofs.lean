import GapLocalSectionMaps.Article

namespace GapLocalSectionMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,M,N,f,U,x,y⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,M,N,f,U,x⟩
  simp
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,U⟩
  exact Iso.hom_inv_id _⟩

end GapLocalSectionMaps.Proofs
