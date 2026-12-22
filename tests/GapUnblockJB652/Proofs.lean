import GapUnblockJB652.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB652.Proofs
open GapUnblockJB652 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg (fun y : _root_.Convexity.StdSimplex ℝ (Fin (z.m.len + 1)) => y.weights z.i) (SimplexCategory.toTopHomeo_naturality_apply z.f z.x)⟩

end GapUnblockJB652.Proofs
