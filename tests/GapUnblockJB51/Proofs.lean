import GapUnblockJB51.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB51.Proofs
open GapUnblockJB51 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro u v ⟨hu, hv⟩
  exact CauSeq.add_limZero hu hv⟩

end GapUnblockJB51.Proofs
