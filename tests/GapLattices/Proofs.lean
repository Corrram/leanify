import GapLattices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLattices.Proofs
open GapLattices Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro L _ a b; exact inf_le_left⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro L _ a b; exact le_sup_left⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro L _ a b; exact inf_le_right⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro L _ a b; exact inf_le_left⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro L _ a b; exact le_sup_left⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro L _ a b c; exact inf_sup_left a b c⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro L _ a b; exact inf_le_left⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro L _ a b; exact le_sup_right⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro L _ a b h; exact le_antisymm h.1 h.2⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro L _ a b h c h2; exact le_trans h h2⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ a; exact bot_le⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ a; exact le_refl a⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ a; exact le_refl a⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ a b h; exact le_antisymm h.1 h.2⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ a; exact bot_le⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ a b h; exact le_antisymm h.1 h.2⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ a b h; exact le_antisymm h.1 h.2⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro L _ _ _ a; exact exists_isCompl a⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro L _ _ _ a; exact exists_isCompl a⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro L _ _ a b; exact inf_le_left⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro L _ _; infer_instance⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro L _ _; infer_instance⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro L _ _; infer_instance⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro L _ _; infer_instance⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro L _ a h; exact h.supIrred⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro L _ a h; exact h.supIrred⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro L _ a h; exact h.infIrred⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro L _ a h; exact h.infIrred⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro L _ A h; exact h.supClosed⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro L _ A h; exact h.infClosed⟩

end GapLattices.Proofs
