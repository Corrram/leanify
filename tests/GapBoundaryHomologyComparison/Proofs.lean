import GapBoundaryHomologyComparison.Article

namespace GapBoundaryHomologyComparison.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,I,J,s,t,e,K,j,⟨h⟩,⟨w⟩⟩
  change IsIso (𝟙 _)
  infer_instance⟩

end GapBoundaryHomologyComparison.Proofs
