import GapSortQC3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC3.Proofs
open GapSortQC3 Leanify.Types

theorem defined0 : wellDefined0 := trivial
theorem defined1 : wellDefined1 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; exact Cardinal.aleph0_lt_continuum⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro c h; exact h.isRegular⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; subst_vars; rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X F c h; obtain ⟨G, rfl, _⟩ := h; exact Filter.univ_mem⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro c C _ h; exact h.2.1⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro c C _ h; obtain ⟨hs, hc, h⟩ := h; have := Fact.mk hc; exact ⟨hs, hc, h.toHasCardinalFilteredGenerator⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro c C _ h; obtain ⟨hs, hc, h⟩ := h; have := Fact.mk hc; exact ⟨hs, hc, h.toHasCardinalFilteredColimits⟩⟩

end GapSortQC3.Proofs
