import GapTuples.Article

/-! # Length and order of tuples -/

namespace GapTuples.Proofs
open GapTuples Leanify.Types

theorem snoc_eq {α : Type} (x : α) (v : List α) : tupleSnoc x v = v ++ [x] := rfl
theorem adjoin_eq {α : Type} (x : α) (s : Multiset α) : tupleAdjoin x s = x ::ₘ s := rfl

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; simp_all [snoc_eq]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; simp_all [snoc_eq]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; simp_all⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; simp_all⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; obtain ⟨rfl, rfl⟩ := h
  simp only [adjoin_eq]; exact Multiset.cons_swap _ _ _⟩

end GapTuples.Proofs
