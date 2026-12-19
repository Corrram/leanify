import GapGradedFunctorComparisons.Article

namespace GapGradedFunctorComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,⟨h⟩,f⟩
  exact ((GradedObject.total ℕ C).mapIso f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,G,f⟩
  exact (mapTrifunctorMapIso f ℕ ℕ ℕ).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,F,X,Y,p,⟨h⟩,f,g⟩
  exact (mapBifunctorMapMapIso F p f g).hom_inv_id⟩

end GapGradedFunctorComparisons.Proofs
