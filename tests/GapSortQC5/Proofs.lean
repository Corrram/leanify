import GapSortQC5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC5.Proofs
open GapSortQC5 Leanify.Types

theorem defined0 : wellDefined0 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro x h; exact h.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro a k l e; obtain ⟨rfl, rfl⟩ := e; exact Cardinal.aleph_le_beth a⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro c h; exact Cardinal.toENat_eq_top.2 h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro c h; exact h.isStrongPrelimit⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ A c X hX h; obtain ⟨hc, h⟩ := h; have := Fact.mk hc; exact ⟨hc, h.le_isCardinalPresentable X hX⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro c hc C _ X Y f h; have := Fact.mk hc; have : CategoryTheory.IsIso f := h; exact ⟨hc, inferInstance⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ A B c e X hX; subst e; exact CategoryTheory.ObjectProperty.le_colimitsCardinalClosure _ _ X hX⟩

end GapSortQC5.Proofs
