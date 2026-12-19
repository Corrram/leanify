import GapHomologyExtensionMaps.Article

namespace GapHomologyExtensionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  simp only [HomologicalComplex.homologyπ_extendHomologyIso_hom]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [HomologicalComplex.extendHomologyIso_hom_homologyι]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ x
  rfl⟩

end GapHomologyExtensionMaps.Proofs
