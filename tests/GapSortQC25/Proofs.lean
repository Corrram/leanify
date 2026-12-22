import GapSortQC25.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC25.Proofs
open GapSortQC25 Leanify.Types

theorem defined0 : wellDefined0 := trivial
theorem defined1 : wellDefined1 := trivial
theorem defined2 : wellDefined2 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro T h; exact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; exact ⟨inferInstanceAs (FirstOrder.Language.IsOrdered FirstOrder.Language.order)⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; let _ := FirstOrder.Ring.compatibleRingOfRing ℚ; exact FirstOrder.Language.Theory.Model.isSatisfiable (T := FirstOrder.Language.Theory.field) ℚ⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; rfl, by
  unfold claim3; intro M _ X φ v h; obtain ⟨L, φ⟩ := φ; obtain ⟨e, h⟩ := h; dsimp only at e; subst e; rw [dite_eq_left rfl]; exact ⟨rfl, FirstOrder.Language.Formula.realize_iff.2 Iff.rfl⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rfl⟩

theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; exact ⟨rfl, fun _ => rfl⟩, by
  unfold claim5; intro M _ T h; subst h; rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; let _ := FirstOrder.Language.orderStructure (M := ℕ); have : FirstOrder.Language.order.OrderedStructure ℕ := ⟨fun _ => Iff.rfl⟩
  exact FirstOrder.Language.Theory.Model.isSatisfiable (T := FirstOrder.Language.order.preorderTheory) ℕ⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; symm; assumption⟩

end GapSortQC25.Proofs
