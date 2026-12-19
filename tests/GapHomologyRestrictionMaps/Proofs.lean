import GapHomologyRestrictionMaps.Article

namespace GapHomologyRestrictionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  simp only [HomologicalComplex.homologyπ_restrictionHomologyIso_hom]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [HomologicalComplex.restrictionHomologyIso_hom_homologyι]⟩

end GapHomologyRestrictionMaps.Proofs
