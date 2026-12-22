import GapUnblockJB1142.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1142.Proofs
open GapUnblockJB1142 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact (Path.Homotopy.subpathTransSubpath z.f z.r z.s z.t).map_one_left z.u⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact (Path.Homotopy.subpathTransSubpath z.f z.r z.s z.t).map_zero_left z.u⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  exact (Path.Homotopy.subpathTransSubpathRefl z.f z.r z.s z.t).map_one_left z.u⟩

end GapUnblockJB1142.Proofs
