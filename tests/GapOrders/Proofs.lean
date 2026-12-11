import GapOrders.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOrders.Proofs
open GapOrders Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ _ a; exact IsSimpleOrder.eq_bot_or_eq_top a⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ _ a h; exact (eq_bot_or_exists_atom_le a).resolve_left h⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ _ a h; exact (eq_top_or_exists_le_coatom a).resolve_left h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ _ _; infer_instance⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ _ _; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ _ _; infer_instance⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ _ _; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ _ a b h; exact exists_le_covBy_of_lt h⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X _ _ a b h; exact exists_covBy_le_of_lt h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ _; infer_instance⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ I h; exact h.IsLowerSet⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ I h; exact h.Directed⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ F h; obtain ⟨x, hx⟩ := h.Nonempty; exact ⟨OrderDual.ofDual x, hx⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ A h a; exact h a⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ A h a; exact h a⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ A h; exact h.1⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ A hA B hB; exact fun s => Set.ext_iff.mp (hA.2 hB.1.1 hB.2) s⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ _ a; exact Set.finite_Iic a⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ _ a; exact Set.finite_Ici a⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X _ _; infer_instance⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro X _ _ a; exact exists_not_le a⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro X _ _ a; exact exists_not_ge a⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro X _ _ a b; exact exists_le_le a b⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro X _ _ _ a; exact Order.le_succ a⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro X _ _ _ a; exact Order.pred_le a⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro X _ a b h; exact h b⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro X _ a b h; exact h b⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro L _ a b; exact Set.left_mem_uIcc⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro X _ a b c h; have h2 : c ∈ Set.uIoo a b := h; rw [Set.uIoo_comm] at h2; exact h2⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro X _ A h; exact Set.Finite.isPWO h⟩
theorem proof30 : obligation30 := ⟨True.intro, by
  unfold claim30; intro X _ A h; exact Set.IsPWO.isWF h⟩
theorem proof31 : obligation31 := ⟨True.intro, by
  unfold claim31; intro X _ Y _ f h; exact ScottContinuous.monotone h⟩
theorem proof32 : obligation32 := ⟨True.intro, by
  unfold claim32; intro X _ Y _ f h; exact LeftOrdContinuous.mono h⟩
theorem proof33 : obligation33 := ⟨True.intro, by
  unfold claim33; intro X _ Y _ f h; exact RightOrdContinuous.mono h⟩
theorem proof34 : obligation34 := ⟨True.intro, by
  unfold claim34; intro X _ Y _ l u h; exact GaloisConnection.monotone_l h⟩

end GapOrders.Proofs
