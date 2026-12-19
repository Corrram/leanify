import GapComplexPlaces.Article

namespace GapComplexPlaces.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, f, φ⟩
  exact congrArg (fun ψ : K →+* ℂ => (⟨K, f, ψ⟩ : FieldComplexPlace)) (NumberField.ComplexEmbedding.involutive_conjugate K φ)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K, f, k, g, a, φ, σ⟩ h
  exact NumberField.ComplexEmbedding.IsConj.isReal_comp h⟩

end GapComplexPlaces.Proofs
