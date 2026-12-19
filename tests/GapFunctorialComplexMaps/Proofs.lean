import GapFunctorialComplexMaps.Article

namespace GapFunctorialComplexMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, i⟩
  classical
  exact ⟨(CategoryTheory.Functor.mapHomologicalComplexIdIso V c).hom_inv_id, (HomologicalComplex.singleCompEvalIsoSelf V c i).hom_inv_id⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, i⟩
  classical
  intro F h
  exact (HomologicalComplex.singleMapHomologicalComplex F c i).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X⟩
  intro F G h k e
  exact ((CategoryTheory.NatIso.mapHomologicalComplex e c).app X).hom_inv_id⟩

end GapFunctorialComplexMaps.Proofs
