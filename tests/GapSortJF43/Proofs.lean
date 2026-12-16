import GapSortJF43.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF43.Proofs
open GapSortJF43 Leanify.Types CategoryTheory

/- affinelocal -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨h1, h2⟩ := h; rw [Set.ext h2]; exact ⟨h1, rfl⟩⟩
/- affinebasechange -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨h1, h2⟩ := h; rw [Set.ext h2]; intro Z X Y S _ _ f g f1 g1 hp hg; obtain ⟨_, hg⟩ := hg; exact ⟨inferInstance, h1 hp hg⟩⟩
/- affinetarget -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; refine (h _).trans ?_; constructor
  · rintro ⟨a, b⟩; exact ⟨b, a⟩
  · rintro ⟨b, a⟩; exact ⟨a, b⟩⟩
/- affinedetermined -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X Y f W V h; obtain ⟨h1, h2⟩ := h; have := h1; have := h2
  exact AlgebraicGeometry.HasAffineProperty.iff_of_isAffine (P := JFMorPropertyOf V) (f := f)⟩

end GapSortJF43.Proofs
