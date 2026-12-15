import GapSortQC9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC9.Proofs
open GapSortQC9 Leanify.Types

theorem defined0 : wellDefined0 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro x y a b h; obtain ⟨h, rfl, rfl⟩ := h; exact ZFSet.rank_lt_of_mem h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro x y a b h e k; subst e; subst k; exact ZFSet.mem_vonNeumann.2 h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro a; exact (ZFSet.isOrdinal_toZFSet a).isTransitive⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro x y z h; obtain ⟨rfl, h⟩ := h; exact ZFSet.mem_powerset.2 h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro x y h z hz; exact ZFSet.mem_of_mem_sInter hz h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro x y z h; exact (ZFSet.pair_injective h).2⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro x y w hw; exact (ZFSet.mem_sdiff.1 hw).1⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro x; exact ZFSet.empty_subset x⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro x y z w u v h; obtain ⟨h1, h2, rfl, rfl⟩ := h; exact ZFSet.pair_mem_prod.2 ⟨h1, h2⟩⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro f x y z w h e k; subst k; subst e; let _ : ZFSet.Definable₁ f := Classical.allZFSetDefinable _; exact ZFSet.mem_image.2 ⟨y, h, rfl⟩⟩

end GapSortQC9.Proofs
