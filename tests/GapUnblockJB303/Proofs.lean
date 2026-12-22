import GapUnblockJB303.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB303.Proofs
open GapUnblockJB303 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨C,c,W,V,w,v,A,o,b,s,q,r,X,Y,f⟩
  rfl⟩

end GapUnblockJB303.Proofs
