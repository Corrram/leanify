import GapUnblockJB779.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB779.Proofs
open GapUnblockJB779 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.le
  let _ := z.lf
  exact z.e.coordChangeL_apply' z.f (R := ℝ) ⟨z.he, z.hf⟩ z.y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  let _ := z.le
  exact z.e.toPretrivialization.symmₗ_linearMapAt (R := ℝ) z.he z.x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ z
  let _ := z.le
  exact z.e.symmₗ_linearMapAt (R := ℝ) z.he z.x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ z
  let _ := z.le
  exact z.e.symmL_continuousLinearMapAt (R := ℝ) z.he z.x⟩

end GapUnblockJB779.Proofs
