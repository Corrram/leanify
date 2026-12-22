import GapHomotopyCoboundaries.Article

namespace GapHomotopyCoboundaries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  exact congrArg (fun z => (⟨x.1,x.2.1,z⟩ : Leanify.Types.DegreeZeroComplexCochain C)) (CochainComplex.HomComplex.δ_ofHomotopy x.2.2.2.2)⟩

end GapHomotopyCoboundaries.Proofs
