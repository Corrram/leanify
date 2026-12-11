import GapSortKN3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortKN3.Proofs
open GapSortKN3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y A B U h x hx; exact (h _).mpr (Or.inl ⟨x, hx, rfl⟩)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X Y A B U h y hy; exact (h _).mpr (Or.inr ⟨y, hy, rfl⟩)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X Y A B U h x hx; rcases (h _).mp hx with ⟨y, hy, e⟩ | ⟨y, _, e⟩; exact Sum.inl_injective e ▸ hy; exact absurd e Sum.inr_ne_inl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X Y A B U h y hy; rcases (h _).mp hy with ⟨z, _, e⟩ | ⟨z, hz, e⟩; exact absurd e Sum.inl_ne_inr; exact Sum.inr_injective e ▸ hz⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X Y s t; rw [Multiset.card_disjSum]; push_cast; rfl⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; subst_vars; exact Finsupp.single_eq_same⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X M _ f x h; exact Finsupp.mem_support_iff.mpr h⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X M _ f g x m h; subst h; have := Classical.decEq X; simp [Finsupp.coe_update]⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X M _ f g x h; subst h; exact Finsupp.erase_same⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X M _ f g A x hx h; subst h; convert Finsupp.filter_apply_pos _ _ hx⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X M _ f g x h; have := Classical.decEq X; have := Classical.decEq M; convert Finsupp.mem_neLocus.mpr h⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X M _ f x h; exact Finsupp.mem_frange.mpr ⟨h, x, rfl⟩⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X M _ h f hfin hf k; subst hf; split; rfl; contradiction⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X x m h; subst h; rw [Finsupp.degree_single]; norm_num⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X x m h; subst h; simp⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X x m h; subst h; simp [Finsupp.multinomial]; rw [Finsupp.prod_single_index] <;> simp⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro R _ X i p h k; subst h; simp⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro R _ X a p h; subst h; simp [MvPolynomial.totalDegree_C]⟩

end GapSortKN3.Proofs
