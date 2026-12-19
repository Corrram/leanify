import GapFiberProductDiagonals.Article

namespace GapFiberProductDiagonals.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,U,V,i,j⟩
  let D := Scheme.Pullback.diagonalCover f U V
  exact le_iSup (fun k : Σ i, (V i).I₀ =>
    @Scheme.Hom.opensRange _ _ (D.f ⟨k.1,k.2,k.2⟩) (D.map_prop ⟨k.1,k.2,k.2⟩)) ⟨i,j⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,U,V,i,j⟩
  exact Iso.hom_inv_id _⟩

end GapFiberProductDiagonals.Proofs
