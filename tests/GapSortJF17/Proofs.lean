import GapSortJF17.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF17.Proofs
open GapSortJF17 Leanify.Types CategoryTheory

/- additivecommutativemonoid -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; assumption, by
  unfold claim0; intro M _ N _ f hf hb; replace hf : ∃ g : M →+ N, ⇑g = f := hf; rw [dite_eq_left hf]
  exact (AddEquiv.ofBijective (Classical.choose hf) (by rw [Classical.choose_spec hf]; exact hb)).toAddCommMonCatIso.isIso_hom⟩
/- additivecommutativemonoidobject -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro M _ N _ f hf X Y g h; obtain ⟨hb, rfl, rfl⟩ := h; replace hf : ∃ g : M →+ N, ⇑g = f := hf
  exact ⟨(AddEquiv.ofBijective (Classical.choose hf) (by rw [Classical.choose_spec hf]; exact hb)).toAddCommMonCatIso⟩⟩
/- additivegroup -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; assumption, by
  unfold claim2; intro M _ N _ f hf hb; replace hf : ∃ g : M →+ N, ⇑g = f := hf; rw [dite_eq_left hf]
  exact ((AddEquiv.ofBijective (Classical.choose hf) (by rw [Classical.choose_spec hf]; exact hb)).toAddGrpIso (X := AddGrpCat.of M) (Y := AddGrpCat.of N)).isIso_hom⟩
/- additivegroupobject -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro M _ N _ f hf X Y g h; obtain ⟨hb, rfl, rfl⟩ := h; replace hf : ∃ g : M →+ N, ⇑g = f := hf
  exact ⟨(AddEquiv.ofBijective (Classical.choose hf) (by rw [Classical.choose_spec hf]; exact hb)).toAddGrpIso (X := AddGrpCat.of M) (Y := AddGrpCat.of N)⟩⟩
/- commutativegroup -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; assumption, by
  unfold claim4; intro M _ N _ f hf hb; replace hf : ∃ g : M →* N, ⇑g = f := hf; rw [dite_eq_left hf]
  exact ((MulEquiv.ofBijective (Classical.choose hf) (by rw [Classical.choose_spec hf]; exact hb)).toCommGrpIso (X := CommGrpCat.of M) (Y := CommGrpCat.of N)).isIso_hom⟩
/- commutativegroupobject -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro M _ N _ f hf X Y g h; obtain ⟨hb, rfl, rfl⟩ := h; replace hf : ∃ g : M →* N, ⇑g = f := hf
  exact ⟨(MulEquiv.ofBijective (Classical.choose hf) (by rw [Classical.choose_spec hf]; exact hb)).toCommGrpIso (X := CommGrpCat.of M) (Y := CommGrpCat.of N)⟩⟩

end GapSortJF17.Proofs
