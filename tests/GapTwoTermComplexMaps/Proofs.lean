import GapTwoTermComplexMaps.Article

namespace GapTwoTermComplexMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, i, j, X, Y, ⟨p⟩, ⟨h⟩, f⟩
  exact ⟨(HomologicalComplex.doubleXIso₀ f p).hom_inv_id, (HomologicalComplex.doubleXIso₁ f p h).hom_inv_id⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, i, j, X, Y, ⟨p⟩, ⟨h⟩, f⟩
  intro T u w b g
  exact HomologicalComplex.mkHomFromDouble_f₀ (f := f) (K := T) p h u w b g⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X, i⟩
  classical
  intro p h
  simp [HomologicalComplex.evalCompCoyonedaCorepresentative, h]⟩

end GapTwoTermComplexMaps.Proofs
