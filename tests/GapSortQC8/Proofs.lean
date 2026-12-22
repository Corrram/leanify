import GapSortQC8.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC8.Proofs
open GapSortQC8 Leanify.Types

theorem defined0 : wellDefined0 := trivial
theorem defined1 : wellDefined1 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro x h; exact h.isTransitive⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro x y a b h; obtain ⟨h, rfl, rfl⟩ := h; exact ZFSet.card_mono h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro x y z h; obtain ⟨h, rfl⟩ := h; intro w hw; exact ZFSet.mem_sUnion.2 ⟨y, h, hw⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro x y h; exact ⟨x, h⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro I x j y h; subst h; exact ZFSet.mem_range.2 ⟨j, rfl⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro I x j y h; subst h; intro z hz; exact ZFSet.mem_iUnion.2 ⟨j, hz⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro x y z h w hw; exact (ZFSet.mem_union.1 hw).elim (fun k => h.1 k) (fun k => h.2 k)⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro x y w hw; exact (ZFSet.mem_inter.1 hw).1⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; exact ZFSet.omega_zero⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro x y z w h; obtain ⟨rfl, h⟩ := h; exact ZFSet.mem_funs.1 h⟩

end GapSortQC8.Proofs
