import GapFamilies.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFamilies.Proofs
open GapFamilies Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro I X A j a ha; exact ⟨j, ha⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro I X A j a h; exact h j⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X z A hA t ht; exact ⟨A, hA, ht⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X z A hA t h; exact h A hA⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro I X _ U hU; convert isOpen_iUnion hU using 1; ext x; exact Set.mem_iUnion.symm⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro I X A h t a hta
  have hd := h (Set.mem_univ t) (Set.mem_univ a) hta
  rw [Function.onFun, Set.disjoint_iff_inter_eq_empty] at hd
  rw [hd]; ext x; exact ⟨fun h => h.elim, fun h => (h : ¬True) trivial |>.elim⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro I X _ A ⟨hc, hl⟩; convert hl.isClosed_iUnion hc using 1; ext x; exact Set.mem_iUnion.symm⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro I P _ x i j h; exact h i j⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X z hz s hs t ht hne
  have : (s ∩ t).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro h; apply hne; rw [h]; ext x; exact ⟨fun h => h.elim, fun h => (h : ¬True) trivial |>.elim⟩
  exact hz s hs t ht this⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ z hz s hs; exact hz.isOpen hs⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X z hz; convert hz.empty_mem using 1; ext x; exact ⟨fun h => (h : ¬True) trivial |>.elim, fun h => h.elim⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X z hz s hs t ht; exact hz.union_mem hs ht⟩

end GapFamilies.Proofs
