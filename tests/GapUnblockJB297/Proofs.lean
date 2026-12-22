import GapUnblockJB297.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB297.Proofs
open GapUnblockJB297 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨J,c,F,d⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro @⟨I,X,t,u,s,p,d⟩ i hi
  exact d.pred_of_mem hi⟩

end GapUnblockJB297.Proofs
