import GapSortS1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortS1.Proofs
open GapSortS1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X l A hA x; rw [hA]; classical exact List.mem_toFinset.symm⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X l; classical exact_mod_cast (List.dedup_sublist l).length_le⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; classical exact List.nodup_dedup _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X l σ hσ x hx; rw [hσ]; classical exact List.formPerm_apply_of_notMem hx⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X l m h; exact_mod_cast (List.IsRotated.perm h).length_eq.symm⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X l x h; exact List.Duplicate.mem h⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X l h; exact List.Palindrome.reverse_eq h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ A hA l x hl; subst hl; exact (Finset.mem_sort _).trans (SMemFinsetOf hA x)⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ l I hI x hx; rw [hI]; exact Ideal.subset_span (show x ∈ {r | r ∈ l} from hx)⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rfl⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X A hA l x hl; subst hl; exact (Finset.mem_toList).trans (SMemFinsetOf hA x)⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X l x h; rw [dite_eq_left h]; classical exact List.next_mem _ _ h⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X l x h; rw [dite_eq_left h]; classical exact List.prev_mem _ _ h⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; subst_vars; simp⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; positivity⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; simp⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X l; exact_mod_cast (show 1 ≤ (List.permutations l).length by rw [List.length_permutations]; exact Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))⟩
end GapSortS1.Proofs
