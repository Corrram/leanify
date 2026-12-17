import GapUnblockJB61.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB61.Proofs
open GapUnblockJB61 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros
  assumption⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros
  subst_vars
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros
  subst_vars
  rfl⟩

end GapUnblockJB61.Proofs
