import GapPseudoTransformations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPseudoTransformations.Proofs
open GapPseudoTransformations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h _ e X
  have : IsIso (h.2.2.2.2.as.app X) := e X
  infer_instance⟩

end GapPseudoTransformations.Proofs
