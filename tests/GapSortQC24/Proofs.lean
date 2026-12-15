import GapSortQC24.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC24.Proofs
open GapSortQC24 Leanify.Types

theorem defined0 : wellDefined0 := trivial
theorem defined1 : wellDefined1 := trivial
theorem defined2 : wellDefined2 := trivial
theorem defined3 : wellDefined3 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro T; exact FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro T h; exact h.isComplete⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; exact inferInstanceAs (FirstOrder.Language.IsAlgebraic FirstOrder.Language.ring)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; exact FirstOrder.Language.aleph0_categorical_dlo⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro M _ A B f h; exact Set.TermDefinable.mono h.1 h.2⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro M _ X φ v h; obtain ⟨L, φ⟩ := φ; obtain ⟨e, h⟩ := h; dsimp only at e; subst e; intro k; obtain ⟨_, k⟩ := k; exact (FirstOrder.Language.Formula.realize_not.1 k) h⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; rfl, by
  unfold claim6; intro M _ X φ v h; obtain ⟨L, φ⟩ := φ; obtain ⟨e, h⟩ := h; dsimp only at e; subst e; rw [dite_eq_left rfl]; exact ⟨rfl, FirstOrder.Language.Formula.realize_imp.2 id⟩⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; let _ := FirstOrder.Language.orderStructure (M := ℕ); have : FirstOrder.Language.order.OrderedStructure ℕ := ⟨fun _ => Iff.rfl⟩
  exact FirstOrder.Language.Theory.Model.isSatisfiable (T := FirstOrder.Language.order.partialOrderTheory) ℕ⟩

end GapSortQC24.Proofs
