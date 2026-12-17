import GapUnblockJB42.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB42.Proofs
open GapUnblockJB42 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; simp_all, by
  unfold claim0; intro p E _ _ F _ _ f x hp
  let fact : Fact (1 ≤ p) := ⟨by simpa using hp⟩
  exact WithLp.norm_fst_le E (WithLp.toLp p (x,f x))⟩

theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; simp_all, by
  unfold claim1; intro I _ E _ _ p f i hp
  let fact : Fact (1 ≤ p) := ⟨by simpa using hp⟩
  let _inst := Fintype.ofFinite I
  exact PiLp.norm_apply_le (WithLp.toLp p f : PiLp p (fun _ : I => E)) i⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; simp_all, by
  unfold claim2; intro I E _ _ p f i hp hf
  have h : 1 ≤ p := by simpa using hp
  rw [dite_eq_left hf]
  exact lp.norm_apply_le_norm (ne_of_gt (zero_lt_one.trans_le h)) (⟨f, hf⟩ : lp (fun _ : I => E) p) i⟩

end GapUnblockJB42.Proofs
