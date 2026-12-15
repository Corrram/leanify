import GapSortQC23.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC23.Proofs
open GapSortQC23 Leanify.Types

theorem defined0 : wellDefined0 := trivial
theorem defined1 : wellDefined1 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; exact inferInstanceAs (FirstOrder.Language.IsRelational FirstOrder.Language.order)⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; exact ⟨0, by norm_num⟩, by
  unfold claim1; simpa using FirstOrder.Field.ACF_isComplete (p := 0) (Or.inr rfl)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro M _ A h; obtain ⟨N, e, _⟩ := h; exact ⟨N, e⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro M _ A _ h; obtain ⟨N, e, h⟩ := h; exact ⟨N, e, h.cg⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro M _ A B D h; exact h.1.mono h.2⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro M _ A B I D h; exact h.1.mono h.2⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro M _ A B R h; exact h.1.mono h.2⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; let _ := FirstOrder.Language.orderStructure (M := ℕ); have : FirstOrder.Language.order.OrderedStructure ℕ := ⟨fun _ => Iff.rfl⟩
  exact FirstOrder.Language.Theory.Model.isSatisfiable (T := FirstOrder.Language.order.linearOrderTheory) ℕ⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro L T h; subst h; rfl⟩

end GapSortQC23.Proofs
