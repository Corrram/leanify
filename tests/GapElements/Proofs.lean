import GapElements.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapElements.Proofs
open GapElements Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro M _ a; exact IsConj.refl a⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro M _ a b h; exact h.symm⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro M _ a; exact mem_conjugatesOf_self⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro M _ a; exact mem_addConjugatesOf_self⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro G _ A a ha; exact Group.subset_conjugatesOfSet ha⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro G _ A a ha; exact AddGroup.subset_addConjugatesOfSet ha⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro G _ a h; exact h⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro G _ a h; exact h⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro M _ _ p h; exact h.isIdempotentElem⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro M _ p h; exact h.not_isAddUnit⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro M _ _ a b h; exact h.1⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro G _ H _ f hf x; exact hf x⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro G _ X f hf x; exact hf x⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro G _ H _ f c x h; exact h x⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X M _ f x h; exact h⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ M _ f; exact Set.toFinite _⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ M _ f; exact Set.toFinite _⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro G _ R _ f hf x y; exact le_sup_iff.mp (hf x y)⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro R _ S _ _ _ f hf x y; exact hf.abv_mul' x y⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro G _ _ _ A a ha; exact ⟨a, ha, le_refl _⟩⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro G _ _ _ A; exact LatticeOrderedAddCommGroup.isSolid_solidClosure A⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro G _ _ _ a; exact posPart_nonneg a⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro G _ _ _ a; exact negPart_nonneg a⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro R _ _ _ _; exact_mod_cast (round_zero (α := R))⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro R _ _ _ _ x; exact Nat.cast_nonneg _⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro R _ _ _ _ x; exact Nat.cast_nonneg _⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro K _ a; exact le_kstar⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro K _ a; exact kstar_idem a⟩

end GapElements.Proofs
