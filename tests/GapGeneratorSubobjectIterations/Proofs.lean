import GapGeneratorSubobjectIterations.Article

namespace GapGeneratorSubobjectIterations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨y⟩,G,X,J,o,b,s,⟨w⟩,⟨h⟩,A,j⟩
  exact CategoryTheory.Functor.map_id _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨y⟩,G,X,J,o,b,s,⟨w⟩,⟨h⟩,A,j⟩
  exact ((IsGrothendieckAbelian.generatingMonomorphisms.transfiniteCompositionOfShapeMapFromBot h A j).isoBot).hom_inv_id⟩

end GapGeneratorSubobjectIterations.Proofs
