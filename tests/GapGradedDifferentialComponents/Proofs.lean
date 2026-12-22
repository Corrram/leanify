import GapGradedDifferentialComponents.Article

namespace GapGradedDifferentialComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  simp only [HomologicalComplex.dgoToHomologicalComplex_obj_d, dite_true]
  rfl⟩

end GapGradedDifferentialComponents.Proofs
