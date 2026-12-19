import GapLocalizationOfComplexes.Article

namespace GapLocalizationOfComplexes.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X, i⟩
  intro d
  exact ((HomologicalComplexUpToQuasiIso.homologyFunctorFactors V c i).app X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X⟩
  intro d h
  exact ((HomologicalComplexUpToQuasiIso.quotientCompQhIso V c).app X).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X⟩
  intro F h p
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, X⟩
  intro F h
  exact (F.mapCochainComplexPlusCompι.app X).hom_inv_id⟩

end GapLocalizationOfComplexes.Proofs
