import GapUnblockJB1299.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1299.Proofs
open GapUnblockJB1299 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.fd
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  exact z.b.orientation_reindex z.e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.fd
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  exact (Orientation.reindex ℝ E z.e).symm_apply_apply _⟩

end GapUnblockJB1299.Proofs
