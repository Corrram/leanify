import GapSortJF10.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF10.Proofs
open GapSortJF10 Leanify.Types CategoryTheory

/- densecover -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact h.isCoverDense'⟩
/- densefull -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact h.isLocallyFull'⟩
/- densefaithful -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; exact h.isLocallyFaithful'⟩
/- densecontinuous -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; have := h; exact inferInstanceAs (CategoryTheory.Functor.IsCocontinuous _ _ _)⟩
/- fulllocally -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; have := h; exact inferInstanceAs (CategoryTheory.Functor.IsLocallyFull _ _)⟩
/- faithfullocally -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; have := h; exact inferInstanceAs (CategoryTheory.Functor.IsLocallyFaithful _ _)⟩
/- coverdensely -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; have := h.1; have := h.2; exact inferInstanceAs (CategoryTheory.Functor.LocallyCoverDense _ _)⟩
/- continuouscover -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; exact CategoryTheory.Functor.isContinuous_of_coverPreserving h.1 h.2⟩
/- inducedcontinuous -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; subst_vars; exact inferInstanceAs (CategoryTheory.Functor.IsContinuous _ _ _)⟩
/- inducedfinest -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; exact CategoryTheory.Functor.le_inducedTopology_iff.2 h⟩
/- restrictedcoarsest -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro C _ D _ J K F h; have := h; have := h.isCoverDense'; have := h.isLocallyFull'; have := h.isLocallyFaithful'
  ext X S; rw [CategoryTheory.Functor.mem_restrictedTopology_iff]; exact h.functorPushforward_mem_iff.symm⟩

end GapSortJF10.Proofs
