import GapCochainBifunctorShifts.Article

namespace GapCochainBifunctorShifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X⟩
  intro F b d Y n h
  exact ⟨(CochainComplex.mapBifunctorShift₁Iso X Y F n).hom_inv_id, (CochainComplex.mapBifunctorShift₂Iso X Y F n).hom_inv_id⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X⟩
  intro F b d h
  exact F.map₂CochainComplex.map_id X⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, X⟩
  intro Y f F b n
  exact (CochainComplex.mappingCone.mapHomologicalComplexXIso' f F n (n+1) rfl).hom_inv_id⟩

end GapCochainBifunctorShifts.Proofs
