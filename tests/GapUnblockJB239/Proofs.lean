import GapUnblockJB239.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB239.Proofs
open GapUnblockJB239 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ f
  exact fun r hr i => f.f.comm r (r+1) i rfl hr⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ f
  let := f.cat
  exact fun n _ _ _ a b => f.f.comm n (n+1) rfl a b⟩

end GapUnblockJB239.Proofs
