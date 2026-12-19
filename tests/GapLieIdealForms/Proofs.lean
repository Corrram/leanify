import GapLieIdealForms.Article

namespace GapLieIdealForms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ i B h
  apply Subtype.ext
  have he : B.val = killingForm K L := h
  cases B with
  | mk f hf =>
    dsimp at he
    subst f
    rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ i h
  let _ := i.property
  exact (congrArg (fun n : ℕ => (n : ℝ)) ((LieAlgebra.derivedLength_zero i.val).mpr h)).trans (Nat.cast_zero)⟩

end GapLieIdealForms.Proofs
