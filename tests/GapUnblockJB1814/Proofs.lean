import GapUnblockJB1814.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1814.Proofs
open GapUnblockJB1814 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.c
  let _ := z.i
  let _ := z.j
  let _ := z.k
  let _ := z.l
  exact congrArg (fun t => z.v t.x) (Subsingleton.elim (PresheafOfModules.Sheafify.SMulCandidate.mk' (M₀ := z.M) (A := z.A) (R := z.R) z.α z.φ z.r z.m z.S z.cover z.u z.w z.hr z.hm z.a z.ha) (PresheafOfModules.Sheafify.smulCandidate (M₀ := z.M) (A := z.A) (R := z.R) z.α z.φ z.r z.m))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

end GapUnblockJB1814.Proofs
