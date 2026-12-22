import GapMatroidJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapMatroidJC1.Proofs
open GapMatroidJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; simp_all [Set.subset_univ], by
  unfold claim0; intro X M hM A B h K hK x hx; exact (hK x).2 (M.closure_subset_closure h hx)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X M hM; exact hM⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; simp_all [Set.subset_univ], by
  unfold claim2; intro X M hM I A h; exact h.closure_eq_closure⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; simp_all [Set.subset_univ], by
  unfold claim3; intro X M hM N hN A h; subst h; exact M.dual_contract A⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; simp_all [Set.subset_univ], by
  unfold claim4; intro X M hM A B h N hN e; subst e; exact ⟨fun k => k.1, fun k => ⟨k, h⟩⟩⟩

theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; simp_all [Set.subset_univ], by
  unfold claim5; intro X M hM A; exact M.eRk_le_eRank A⟩

end GapMatroidJC1.Proofs
