import GapUnblockJB1254.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1254.Proofs
open GapUnblockJB1254 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ : Nonempty z.s := ⟨z.q, z.hq⟩
  let _ := z.project
  exact z.s.signedInfDist_apply_self z.p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ : Nonempty z.s := ⟨z.q, z.hq⟩
  let _ := z.project
  exact le_trans (norm_nonneg _) (z.s.signedInfDist_apply_self z.p).symm.le⟩

end GapUnblockJB1254.Proofs
