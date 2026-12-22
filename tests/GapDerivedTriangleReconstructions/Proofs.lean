import GapDerivedTriangleReconstructions.Article

namespace GapDerivedTriangleReconstructions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,d,S,⟨h⟩⟩
  exact (DerivedCategory.triangleOfSESIso h).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,d,X,Y,n,f⟩
  exact (((DerivedCategory.Plus.singleFunctors C).functor n).mapIso f).hom_inv_id⟩

end GapDerivedTriangleReconstructions.Proofs
