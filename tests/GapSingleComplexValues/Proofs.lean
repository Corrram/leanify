import GapSingleComplexValues.Article

namespace GapSingleComplexValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, i, A⟩
  classical
  exact (HomologicalComplex.singleObjXSelf c i A).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, i, A⟩
  classical
  exact (HomologicalComplex.singleObjCyclesSelfIso c i A).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, i, A⟩
  classical
  exact (HomologicalComplex.singleObjOpcyclesSelfIso c i A).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, I, c, i, A⟩
  classical
  exact (HomologicalComplex.singleObjHomologySelfIso c i A).hom_inv_id⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨V, v, a, I, c, i, A⟩
  classical
  exact (HomologicalComplex.singleObjXIsoOfEq c i A i rfl).hom_inv_id⟩

end GapSingleComplexValues.Proofs
