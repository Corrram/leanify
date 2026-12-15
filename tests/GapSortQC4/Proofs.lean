import GapSortQC4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC4.Proofs
open GapSortQC4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro a b h k l e; obtain ⟨rfl, rfl⟩ := e; exact Cardinal.aleph_lt_aleph.2 h⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; exact ⟨⟨3, by norm_num⟩, fun _ => ⟨3, by norm_num⟩⟩, by
  unfold claim1; intro n h; subst h; simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro c h; exact h.isStrongLimit⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro c C _ h; obtain ⟨hs, hc, h⟩ := h; have := Fact.mk hc; have := h; exact ⟨hs, hc, inferInstance⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ X c d h; obtain ⟨⟨hc, h⟩, hl, hd⟩ := h; have := Fact.mk hc; have := Fact.mk hd; have := h; exact ⟨hd, CategoryTheory.isCardinalPresentable_of_le X hl⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro c d C _ D _ F h; obtain ⟨⟨hc, h⟩, hl, hd⟩ := h; have := Fact.mk hc; have := Fact.mk hd; have := h; exact ⟨hd, CategoryTheory.Functor.isCardinalAccessible_of_le F hl⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ D _ F c X h; obtain ⟨⟨hc, h⟩, _, hX⟩ := h; have := Fact.mk hc; exact ⟨hc, h.le_inverseImage_isCardinalPresentable X hX⟩⟩

end GapSortQC4.Proofs
