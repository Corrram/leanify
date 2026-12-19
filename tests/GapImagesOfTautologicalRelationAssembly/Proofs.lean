import GapImagesOfTautologicalRelationAssembly.Article

namespace GapImagesOfTautologicalRelationAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.a
  let _ := D.n
  let _ := D.b
  exact D.u.linearCombination_var_relation (Module.Presentation.tautological.R.add (A := D.R) D.y D.z)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.a
  let _ := D.n
  let _ := D.b
  exact D.u.linearCombination_var_relation (Module.Presentation.tautological.R.smul (A := D.R) D.c D.y)⟩

end GapImagesOfTautologicalRelationAssembly.Proofs
