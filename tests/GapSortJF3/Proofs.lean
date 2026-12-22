import GapSortJF3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF3.Proofs
open GapSortJF3 Leanify.Types CategoryTheory

/- projectiveaffine -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact (WeierstrassCurve.Projective.equation_some _ _).2 h⟩
/- projectiveon -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact h.1⟩
/- projectiveneg -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; assumption, by
  unfold claim2; intros; rename_i h; exact WeierstrassCurve.Projective.nonsingular_neg h⟩
/- projectivesum -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; rename_i h; exact h, by
  unfold claim3; intros; rename_i h; exact WeierstrassCurve.Projective.nonsingular_add h.1 h.2⟩
/- projectivedbl -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; rename_i h; exact ⟨⟨h, h⟩, h⟩, by
  unfold claim4; intros; exact WeierstrassCurve.Projective.add_self _⟩
/- projectiveadd -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; constructor <;> constructor <;> assumption, by
  unfold claim5; intros; rename_i h; exact WeierstrassCurve.Projective.add_of_not_equiv fun ⟨c, hc⟩ => h ⟨c, hc⟩⟩

end GapSortJF3.Proofs
