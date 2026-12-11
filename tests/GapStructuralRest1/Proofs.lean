import GapStructuralRest1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStructuralRest1.Proofs
open GapStructuralRest1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact Matrix.trace_kronecker _ _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; have hf : _ := funext fun r => funext fun s => h r s; subst hf; exact Matrix.trace_kronecker _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i hv; rw [hv]; rfl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; intro i j hij; exact h (fun e => hij (congrArg Prod.fst e))⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h p q; obtain ⟨i, k⟩ := p; obtain ⟨j, l⟩ := q; erw [Matrix.blockDiagonal_apply']; split_ifs with hk; exacts [(by subst hk; rfl), h (fun e => hk (congrArg Prod.snd e))]⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; exact h.symm⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; exact h.1.1⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact inferInstance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; exact ⟨inferInstance, inferInstance, inferInstance⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; obtain ⟨Q, rfl, -⟩ := h; exact Q.map_zero⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; exact Filter.CardinalGenerateSets.basic h⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; assumption⟩

end GapStructuralRest1.Proofs
