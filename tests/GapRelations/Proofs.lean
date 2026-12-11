import GapRelations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRelations.Proofs
open GapRelations Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ a b h; exact h.lt⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ a b h; exact h.wcovBy⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ a; exact WCovBy.refl a⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ _ a h; exact h.1⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ _ a h; exact h.1⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ a h; exact h.isSuccPrelimit⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ a h; exact h.isPredPrelimit⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ a h; exact h.not_isMin⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro M _ a h; exact h.isRegular⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro M _ a h; subst h; exact isRegular_one⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro M _ a b h; exact h.symm⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ _ a b h; exact h.symm⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ x; exact specializes_rfl⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ x y h; exact h.specializes⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ x y h; exact h.symm⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ A hA B hB; exact hA.subset hB⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ Y _ f hf; exact hf.denseRange⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ Y _ f hf; exact hf.isUniformInducing⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ Y _ f hf; exact hf.injective⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X _ A r; exact Metric.isOpen_thickening⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro X _ A r; exact Metric.isClosed_cthickening⟩

end GapRelations.Proofs
