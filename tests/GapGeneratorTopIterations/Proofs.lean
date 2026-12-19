import GapGeneratorTopIterations.Article

namespace GapGeneratorTopIterations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨y⟩,G,X,J,o,b,s,⟨w⟩,A,f,⟨m⟩,⟨h⟩,j,k⟩
  exact ((IsGrothendieckAbelian.generatingMonomorphisms.transfiniteCompositionOfShapeOfEqTop h (f := f) (j := j) k).isoBot).hom_inv_id⟩

end GapGeneratorTopIterations.Proofs
