import GapUnblockJB486.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB486.Proofs
open GapUnblockJB486 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact congrArg (fun f : SchwartzMap (EuclideanSpace ℝ (Fin p.n)) ℝ => f p.x) (LineDeriv.laplacianCLM_eq_sum p.b p.f)⟩

end GapUnblockJB486.Proofs
