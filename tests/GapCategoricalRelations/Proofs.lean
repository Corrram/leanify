import GapCategoricalRelations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCategoricalRelations.Proofs
open GapCategoricalRelations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i R
  exact R.2.2.2.2.reflexivity₁⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i R
  exact R.2.2.2.2.symmetry₁⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i R
  exact ⟨R.2.2.2.2.isLimit⟩⟩

end GapCategoricalRelations.Proofs
