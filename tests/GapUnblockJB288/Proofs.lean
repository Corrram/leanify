import GapUnblockJB288.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB288.Proofs
open GapUnblockJB288 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨K,X,Y,P,Q,k,x,m,p,a,y,n,q,b,f⟩
  exact f.isometry⟩

end GapUnblockJB288.Proofs
