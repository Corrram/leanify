import GapCylinderProjectionMaps.Article

namespace GapCylinderProjectionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X⟩
  classical
  intro i j h
  exact HomologicalComplex.cylinder.inlX_π X i j h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X⟩
  classical
  intro i
  exact HomologicalComplex.cylinder.inrX_π X i⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X⟩
  classical
  intro h
  exact HomologicalComplex.cylinder.πCompι₀Homotopy.nullHomotopicMap_eq X h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, I, c, X⟩
  classical
  intro F h p
  exact (HomologicalComplex.cylinder.mapHomologicalComplexObjIso X F p).hom_inv_id⟩

end GapCylinderProjectionMaps.Proofs
