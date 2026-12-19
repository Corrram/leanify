import GapHomotopyQuotientFactorizations.Article

namespace GapHomotopyQuotientFactorizations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,F,⟨h⟩⟩
  exact ((ComplexShape.up ℤ).strictUniversalPropertyFixedTargetQuotient (fun j => ⟨j-1, by simp⟩) C C).fac F h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,F,⟨u⟩,⟨v⟩,w⟩
  exact (F.mapHomologicalComplexUpToQuasiIsoFactors (.up ℤ)).hom_inv_id⟩

end GapHomotopyQuotientFactorizations.Proofs
