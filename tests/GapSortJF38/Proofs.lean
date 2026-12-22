import GapSortJF38.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF38.Proofs
open GapSortJF38 Leanify.Types CategoryTheory

/- exteriorone -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; exact ⟨1, by norm_num⟩, by
  unfold claim0; intro n hn R _ X Y g h; subst h; rw [Nat.floor_one]; exact ⟨ModuleCat.exteriorPower.iso₁ X⟩⟩
/- exteriormap -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro n hn; intros; obtain ⟨⟨k, rfl⟩, hk⟩ := hn; exact ⟨k.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hk)⟩, by
  unfold claim1; intro n hn R _ X Y g h; have := h; exact inferInstanceAs (CategoryTheory.IsIso ((ModuleCat.exteriorPower.functor R ⌊n⌋₊).map g))⟩
/- tensoralgebramap -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; have := h; infer_instance⟩
/- tensoralgebraobject -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨⟨i⟩, rfl, rfl⟩ := h; exact ⟨(AlgCat.tensorAlgebra _).mapIso i⟩⟩

end GapSortJF38.Proofs
