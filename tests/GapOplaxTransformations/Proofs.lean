import GapOplaxTransformations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOplaxTransformations.Proofs
open GapOplaxTransformations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h _ e X
  have : IsIso (h.2.2.2.2.as.app X) := e X
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h _ e X
  have : IsIso (h.2.2.2.2.as.app X) := e X
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i P _ _ _ h _ _ f
  rw [h]
  exact (P.2.naturality f).isIso_hom⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i h _ e X
  have : IsIso (h.2.2.2.2.as.app X) := e X
  infer_instance⟩

end GapOplaxTransformations.Proofs
