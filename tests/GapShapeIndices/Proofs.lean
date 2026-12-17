import GapShapeIndices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapShapeIndices.Proofs
open GapShapeIndices Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i J i h
  change i.1 = J at h
  subst J
  exact ⟨i.2⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i J i h
  change i.1 = J at h
  subst J
  exact ⟨i.2⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i J i h
  change i.1 = J at h
  subst J
  exact ⟨i.2⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i J i h
  change i.1 = J at h
  subst J
  exact ⟨i.2⟩⟩

end GapShapeIndices.Proofs
