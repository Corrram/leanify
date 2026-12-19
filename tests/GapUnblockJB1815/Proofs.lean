import GapUnblockJB1815.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1815.Proofs
open GapUnblockJB1815 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.c
  let _ := z.i
  let _ := z.j
  let _ := z.k
  let _ := z.l
  exact Subsingleton.elim _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.c
  let _ := z.i
  let _ := z.j
  let _ := z.k
  let _ := z.l
  exact (PresheafOfModules.Sheafify.SMulCandidate.mk' (M₀ := z.M) (A := z.A) (R := z.R) z.α z.φ z.r z.m z.S z.cover z.u z.w z.hr z.hm z.a z.ha).h⟩

end GapUnblockJB1815.Proofs
