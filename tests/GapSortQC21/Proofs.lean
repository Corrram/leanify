import GapSortQC21.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC21.Proofs
open GapSortQC21 Leanify.Types

theorem defined0 : wellDefined0 := trivial

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; rfl, by
  unfold claim0; intro M _ T h; subst h; exact ⟨rfl, rfl, inferInstance⟩⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; rfl, by
  unfold claim1; intro M _ _; exact FirstOrder.Language.completeTheory.isComplete _ M⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro M _ _ T h; obtain ⟨L, T⟩ := T; obtain ⟨_, e, h⟩ := h; dsimp only at e; subst e; have := h; exact FirstOrder.Language.Theory.Model.isSatisfiable M⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro L K; simp [QCLangCardOf, QCLangSumOf, FirstOrder.Language.card_sum, add_comm]⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X A; exact FirstOrder.Language.card_constantsOn⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro L X A a b h; obtain ⟨rfl, rfl⟩ := h; simp [QCLangCardOf, QCLangWithConstantsOf, FirstOrder.Language.card_withConstants]⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; rfl, by
  unfold claim6; intro M _ _; exact FirstOrder.Language.completeTheory.isComplete _ M⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; exact inferInstanceAs (FirstOrder.Language.IsAlgebraic FirstOrder.Language.presburger)⟩

theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; exact ⟨0, by norm_num⟩, by
  unfold claim8; let _ := FirstOrder.Ring.compatibleRingOfRing ℚ; rw [Nat.floor_zero]; exact FirstOrder.Language.Theory.Model.isSatisfiable (T := FirstOrder.Language.Theory.fieldOfChar 0) ℚ⟩

end GapSortQC21.Proofs
