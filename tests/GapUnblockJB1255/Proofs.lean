import GapUnblockJB1255.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1255.Proofs
open GapUnblockJB1255 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ : Nonempty z.s := ⟨z.q, z.hq⟩
  let _ := z.project
  exact AffineSubspace.signedInfDist_apply_of_mem z.p z.hq⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ : Nonempty z.s := ⟨z.q, z.hq⟩
  let _ := z.project
  exact AffineSubspace.signedInfDist_eq_signedDist_of_mem (p := z.p) z.hq⟩

end GapUnblockJB1255.Proofs
