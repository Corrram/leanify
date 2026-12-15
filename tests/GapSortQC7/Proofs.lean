import GapSortQC7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC7.Proofs
open GapSortQC7 Leanify.Types

theorem defined0 : wellDefined0 := trivial
theorem defined1 : wellDefined1 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; exact Ordinal.card_omega0⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro a; simp [QCOrdCardOf, QCOmegaOf, QCAlephOf]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro a; exact Ordinal.isInitial_preOmega a⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; exact Ordinal.isPrincipal_add_omega0⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro a b c h d e k; obtain ⟨rfl, rfl⟩ := k; exact Ordinal.veblen_lt_veblen_iff_right.2 h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro a b h c d e; obtain ⟨rfl, rfl⟩ := e; exact Ordinal.gamma_lt_gamma.2 h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro a b c h e; subst h; subst e; exact Ordinal.veblen_invVeblen₁_invVeblen₂ a⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro a b h c d f e; obtain ⟨rfl, rfl⟩ := e; exact Ordinal.deriv_strictMono f h⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro a b c f h; obtain ⟨⟨g, hg, _⟩, hc⟩ := h; have := (g ⟨c, hc⟩).2; rw [← hg ⟨c, hc⟩]; exact this⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X A a s hs B hB; subst hB; exact MeasurableSpace.self_subset_generateMeasurableRec A a hs⟩

theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; intros; exact ⟨0, by norm_num⟩, by
  unfold claim10; intro X _ A a h; subst h; simp⟩

end GapSortQC7.Proofs
