import GapOrder.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOrder.Proofs
open GapOrder Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ _ _ _ h => h.continuous⟩
theorem proof1 : obligation1 := ⟨True.intro, fun _ _ _ _ _ h => h.measurable⟩
theorem proof2 : obligation2 := ⟨True.intro, fun _ _ _ h => h⟩
theorem proof3 : obligation3 := ⟨True.intro, fun _ _ _ h _ ha _ hab => h hab ha⟩
theorem proof4 : obligation4 := ⟨True.intro, fun _ _ _ h _ ha _ hab => h hab ha⟩
theorem proof5 : obligation5 := ⟨True.intro, fun _ _ _ h _ ha _ hb => h _ ha _ hb⟩
theorem proof6 : obligation6 := ⟨True.intro, fun _ _ _ _ _ ht _ ⟨ha, e⟩ h => h ht ha e⟩
theorem proof7 : obligation7 := ⟨True.intro, fun _ _ _ _ _ _ hb h => h hb⟩
theorem proof8 : obligation8 := ⟨True.intro, fun _ _ _ _ _ h => h.injOn⟩
theorem proof9 : obligation9 := ⟨True.intro, by unfold claim9; intro X _ _ a b h; exact eq_zero_or_eq_zero_of_mul_eq_zero h⟩
theorem proof10 : obligation10 := ⟨True.intro, by unfold claim10; intro X _ _ a; exact exists_gt a⟩
theorem proof11 : obligation11 := ⟨True.intro, by unfold claim11; intro X _ _ a; exact exists_lt a⟩
theorem proof12 : obligation12 := ⟨True.intro, by unfold claim12; intro X _ _ _ a; exact isClosed_Iic⟩
theorem proof13 : obligation13 := ⟨True.intro, by unfold claim13; intro X _ _ a b; exact directed_of (· ≤ ·) a b⟩
theorem proof14 : obligation14 := ⟨True.intro, fun _ _ _ _ _ h => h⟩
theorem proof15 : obligation15 := ⟨True.intro, by unfold claim15; intro X _ _ a; exact Order.le_succ a⟩
theorem proof16 : obligation16 := ⟨True.intro, by unfold claim16; intro X _ _ a b h; exact Order.succ_le_succ h⟩
theorem proof17 : obligation17 := ⟨True.intro, by unfold claim17; intro X _ _ a; exact Order.pred_le a⟩
theorem proof18 : obligation18 := ⟨True.intro, by unfold claim18; intro G _ A h a ha b hb c hc; exact h ha hb hc.1 hc.2⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro R _ I x hx
  show x ∈ ((Ideal.span (I : Set R)).radical : Set R)
  rw [Ideal.span_eq]; exact Ideal.le_radical hx⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro R _ I
  exact Leanify.Types.isIdealOf_univ.mpr ⟨I.radical, by simp [Leanify.Types.radicalOf]⟩⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro R _ I x hx
  show x ∈ ((Ideal.span (I : Set R)).jacobson : Set R)
  rw [Ideal.span_eq]; exact Ideal.le_jacobson hx⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro R _ I J x hx
  show x ∈ ((Ideal.span (I : Set R) ⊔ Ideal.span (J : Set R) : Ideal R) : Set R)
  rw [Ideal.span_eq, Ideal.span_eq]; exact Ideal.mem_sup_left hx⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro R _ I J x hx y hy
  show x * y ∈ ((Ideal.span (I : Set R) * Ideal.span (J : Set R) : Ideal R) : Set R)
  rw [Ideal.span_eq, Ideal.span_eq]; exact Ideal.mul_mem_mul hx hy⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro E _ _ S x y hy hx
  exact (Submodule.mem_orthogonal _ _).1 hx y (Submodule.subset_span hy)⟩
theorem proof25 : obligation25 := ⟨True.intro, by unfold claim25; intro M _ a; exact add_zero a⟩
theorem proof26 : obligation26 := ⟨True.intro, by unfold claim26; intro G _ a; exact add_neg_cancel a⟩
theorem proof27 : obligation27 := ⟨True.intro, by unfold claim27; intro M _ a b; exact add_comm a b⟩
theorem proof28 : obligation28 := ⟨True.intro, by unfold claim28; intro X _ a b h; exact Set.left_mem_Icc.2 h⟩
theorem proof29 : obligation29 := ⟨True.intro, by unfold claim29; intro X _ a b c h; exact h.1⟩
theorem proof30 : obligation30 := ⟨True.intro, fun _ _ h _ ha _ hb => h ha hb⟩
theorem proof31 : obligation31 := ⟨True.intro, by unfold claim31; intro R _ a b h; exact h.symm⟩
theorem proof32 : obligation32 := ⟨True.intro, by
  unfold claim32; intro X A B x ⟨hA, hB⟩
  exact Or.inl ⟨hA, hB⟩⟩

end GapOrder.Proofs
