import GapUnblockJB80.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB80.Proofs
open GapUnblockJB80 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ A
  let _ := A.uniformStruct
  let _ := A.separation
  exact inferInstanceAs (T2Space A.space)⟩

end GapUnblockJB80.Proofs
