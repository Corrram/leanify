import GapUnblockJB285.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB285.Proofs
open GapUnblockJB285 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨E,F,e,ne,f,nf,U,n,g⟩
  exact ⟨g.hasCompactSupport',g.tsupport_subset'⟩⟩

end GapUnblockJB285.Proofs
