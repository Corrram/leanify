import GapUnblockJB284.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB284.Proofs
open GapUnblockJB284 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨E,F,e,f,ie,fd,ms,bs,cf,vf,s,p,hp,g⟩
  exact g.bessel_toDistr_eq_toLp⟩

end GapUnblockJB284.Proofs
