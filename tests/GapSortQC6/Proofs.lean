import GapSortQC6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC6.Proofs
open GapSortQC6 Leanify.Types

theorem defined0 : wellDefined0 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ A; exact Ordinal.card_type _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; exact Ordinal.isPrincipal_mul_omega0⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; exact ⟨0, by norm_num⟩, by
  unfold claim2; intro a b f h; subst h; simp⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro a b h c d e; obtain ⟨rfl, rfl⟩ := e; exact Ordinal.veblen_lt_veblen_iff_right.2 h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro a b f h; subst h; exact Ordinal.le_nfp f a⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro I f a b h; subst h; exact Ordinal.le_nfpFamily f a⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro a b h c d I f e; obtain ⟨rfl, rfl⟩ := e; exact Ordinal.derivFamily_strictMono f h⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro a b h; subst h; exact Ordinal.pred_le_self a⟩

theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intro X R x a h; have w : Acc R x := (IsWellOrder.wf (self := h)).apply x
  exact ⟨w, fun _ => w⟩, by
  unfold claim8; intros; subst_vars; rfl⟩

theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intro X _ f hf x a; exact ⟨⟨f, hf⟩, rfl⟩, by
  unfold claim9; intro X _ f hf x a; have h : ∃ g : X →o X, ⇑g = f := ⟨⟨f, hf⟩, rfl⟩; rw [dite_eq_left h]; exact OrdinalApprox.le_lfpApprox ..⟩

theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; intro X _ f hf x a; exact ⟨⟨f, hf⟩, rfl⟩, by
  unfold claim10; intro X _ f hf x a; have h : ∃ g : X →o X, ⇑g = f := ⟨⟨f, hf⟩, rfl⟩; rw [dite_eq_left h]; exact OrdinalApprox.gfpApprox_le ..⟩

end GapSortQC6.Proofs
