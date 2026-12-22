import GapComplexMultiplication.Article

namespace GapComplexMultiplication.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, f, ⟨n⟩, ⟨c⟩, a⟩
  exact congrArg (fun y => (⟨K, f, ⟨n⟩, ⟨c⟩, y⟩ : CMFieldEntry)) (NumberField.IsCMField.complexConj_apply_apply K a)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K, f, ⟨n⟩, ⟨c⟩, a⟩ h
  exact congrArg (fun y => (⟨K, f, ⟨n⟩, ⟨c⟩, y⟩ : CMIntegralUnit)) ((NumberField.IsCMField.unitsComplexConj_eq_self_iff K a).mpr h)⟩

end GapComplexMultiplication.Proofs
