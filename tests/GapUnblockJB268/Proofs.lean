import GapUnblockJB268.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB268.Proofs
open GapUnblockJB268 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨E,F,e,me,g,mf,n,K,f⟩
  exact f.zero_on_compl'⟩

end GapUnblockJB268.Proofs
