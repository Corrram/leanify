import GapCategories.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCategories.Proofs
open GapCategories Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ W X Y Z f g h; exact CategoryTheory.Category.assoc f g h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ X Y f; exact CategoryTheory.Category.id_comp f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ X Y f; exact CategoryTheory.Category.comp_id f⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ X Y Z f g ⟨hf, hg⟩; exact CategoryTheory.mono_comp f g⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ X Y Z f hf g hg; exact CategoryTheory.epi_comp f g⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ X Y f hf; infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ X Y f hf; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro C _ X; infer_instance⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro C _ X Y f hf; exact ⟨CategoryTheory.inv f, CategoryTheory.IsIso.hom_inv_id f⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro C _ X Y Z f hf g h e; exact (CategoryTheory.cancel_mono f).mp e⟩

end GapCategories.Proofs
