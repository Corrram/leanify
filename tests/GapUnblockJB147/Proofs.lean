import GapUnblockJB147.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB147.Proofs
open GapUnblockJB147 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro s
  exact neg_neg _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro P
  exact fun U => (P.2.2.obj U).one_mem⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro A
  exact A.V_id⟩

end GapUnblockJB147.Proofs
