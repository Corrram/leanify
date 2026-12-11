import GapFields.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFields.Proofs
open GapFields Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ _ a; exact add_zero a⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ _ _ _ a; exact mul_one a⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ _ a b; exact mul_comm a b⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ L _ _ _ a b; exact mul_comm a b⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ A _ _ _ a; exact mul_one a⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ A _ _ _ a; exact mul_one a⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ A _ _ _ a; exact mul_one a⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ A _ _ _ a; exact mul_one a⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro K _ A _ _ _ a; exact mul_one a⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro K _ L _ _ _ a; exact mul_one a⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro K _ _ L _ _ _ a; exact mul_one a⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro R _ M _ _ _ x; exact add_zero x⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro R _ M _ _ _ x; exact add_zero x⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R _ M _ _ _ x; exact add_zero x⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro R _ M _ _ _ x; exact add_zero x⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro R _ _ a; exact add_zero a⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro R _ _ a; exact mul_one a⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro R _ _ a; exact mul_one a⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro R _ _ a; exact mul_one a⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro K _ L _ _ x; exact IsConjRoot.refl⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro R _ K _ _ _ x h; exact h.isAlmostIntegral⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro K _ _; have hK : NumberField K := inferInstance; simp only [nfUnitRankOf, nfRealPlacesOf, nfComplexPlacesOf, hK, ↓reduceDIte]; 
  have h1 : 1 ≤ NumberField.InfinitePlace.nrRealPlaces K + NumberField.InfinitePlace.nrComplexPlaces K := by
    rw [← NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]; exact Fintype.card_pos
  rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, Nat.cast_sub h1]
  push_cast; ring⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro K _ _; have hK : NumberField K := inferInstance; simp only [nfRegulatorOf, hK, ↓reduceDIte]; exact NumberField.Units.regulator_pos K⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro K _ _; have hK : NumberField K := inferInstance; simp only [nfTorsionOrderOf, hK, ↓reduceIte]; exact_mod_cast NumberField.Units.torsionOrder_pos K⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro K _ _; have hK : NumberField K := inferInstance; simp only [nfClassNumberOf, hK, ↓reduceDIte]; exact_mod_cast NumberField.classNumber_pos K⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro K _ _ a; have hK : NumberField K := inferInstance; simp only [hK, ↓reduceDIte]; exact NumberField.house_nonneg a⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro K _ _; have hK : NumberField K := inferInstance; simp only [nfDiscrOf, hK, ↓reduceDIte]; exact_mod_cast NumberField.discr_ne_zero K⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro R _ a; exact Nat.cast_nonneg _⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro K _ _; exact Differential.logDeriv_one⟩

end GapFields.Proofs
