import GapSortJF16.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF16.Proofs
open GapSortJF16 Leanify.Types CategoryTheory

/- monoid -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; assumption, by
  unfold claim0; intro M _ N _ f hf hb; replace hf : ∃ g : M →* N, ⇑g = f := hf; rw [dite_eq_left hf]
  exact (MulEquiv.ofBijective (Classical.choose hf) (by rw [Classical.choose_spec hf]; exact hb)).toMonCatIso.isIso_hom⟩
/- monoidobject -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro M _ N _ f hf X Y g h; obtain ⟨hb, rfl, rfl⟩ := h; replace hf : ∃ g : M →* N, ⇑g = f := hf
  exact ⟨(MulEquiv.ofBijective (Classical.choose hf) (by rw [Classical.choose_spec hf]; exact hb)).toMonCatIso⟩⟩
/- commutativemonoid -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; assumption, by
  unfold claim2; intro M _ N _ f hf hb; replace hf : ∃ g : M →* N, ⇑g = f := hf; rw [dite_eq_left hf]
  exact (MulEquiv.ofBijective (Classical.choose hf) (by rw [Classical.choose_spec hf]; exact hb)).toCommMonCatIso.isIso_hom⟩
/- commutativemonoidobject -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro M _ N _ f hf X Y g h; obtain ⟨hb, rfl, rfl⟩ := h; replace hf : ∃ g : M →* N, ⇑g = f := hf
  exact ⟨(MulEquiv.ofBijective (Classical.choose hf) (by rw [Classical.choose_spec hf]; exact hb)).toCommMonCatIso⟩⟩
/- additivemonoid -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; assumption, by
  unfold claim4; intro M _ N _ f hf hb; replace hf : ∃ g : M →+ N, ⇑g = f := hf; rw [dite_eq_left hf]
  exact (AddEquiv.ofBijective (Classical.choose hf) (by rw [Classical.choose_spec hf]; exact hb)).toAddMonCatIso.isIso_hom⟩
/- additivemonoidobject -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro M _ N _ f hf X Y g h; obtain ⟨hb, rfl, rfl⟩ := h; replace hf : ∃ g : M →+ N, ⇑g = f := hf
  exact ⟨(AddEquiv.ofBijective (Classical.choose hf) (by rw [Classical.choose_spec hf]; exact hb)).toAddMonCatIso⟩⟩

end GapSortJF16.Proofs
