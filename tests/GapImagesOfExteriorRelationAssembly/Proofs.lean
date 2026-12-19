import GapImagesOfExteriorRelationAssembly.Article

namespace GapImagesOfExteriorRelationAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.a
  let _ := D.n
  let _ := D.b
  let _ := D.d
  exact D.u.linearCombination_var_relation (exteriorPower.presentation.Rels.add (R := D.R) D.f D.i D.y D.z)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.a
  let _ := D.n
  let _ := D.b
  let _ := D.d
  exact D.u.linearCombination_var_relation (exteriorPower.presentation.Rels.smul (R := D.R) D.f D.i D.c D.y)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.a
  let _ := D.n
  let _ := D.b
  let _ := D.d
  exact D.u.linearCombination_var_relation (exteriorPower.presentation.Rels.alt (R := D.R) D.f D.i D.j D.h D.k)⟩

end GapImagesOfExteriorRelationAssembly.Proofs
