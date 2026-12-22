import GapChosenProductTensors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapChosenProductTensors.Proofs
open GapChosenProductTensors Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact CartesianMonoidalCategory.ofChosenFiniteProducts.id_tensorHom_id S.P S.X S.Y⟩

end GapChosenProductTensors.Proofs
