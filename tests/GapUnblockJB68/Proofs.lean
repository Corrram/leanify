import GapUnblockJB68.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB68.Proofs
open GapUnblockJB68 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X p A hA B hB x hx
  apply (hB x).mpr
  have h : p.config x = true := (hA x).mp hx
  by_contra hn
  rw [p.condition x hn] at h
  contradiction⟩

end GapUnblockJB68.Proofs
