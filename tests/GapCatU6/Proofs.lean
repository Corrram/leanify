import GapCatU6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatU6.Proofs
open GapCatU6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ X Y Q f g c ⟨w, ⟨l⟩⟩; exact CategoryTheory.Limits.epi_of_isColimit_cofork l⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ K X Y k f ⟨w, ⟨l⟩⟩; exact CategoryTheory.Limits.mono_of_isLimit_fork l⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ X Y Q f c ⟨w, ⟨l⟩⟩; exact CategoryTheory.Limits.epi_of_isColimit_cofork l⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ D _ L W h; exact h.inverts⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ A X hX; exact CategoryTheory.ObjectProperty.le_isoClosure _ X hX⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ W X Y f hf; exact CategoryTheory.MorphismProperty.le_isoClosure _ _ hf⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ W; exact (inferInstance : (UMorphismPropertyOf W).rlp.IsMultiplicative)⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro C _ W; exact (inferInstance : (UMorphismPropertyOf W).llp.IsMultiplicative)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro C _ D _ F W X Y f hf; exact hf⟩
end GapCatU6.Proofs
