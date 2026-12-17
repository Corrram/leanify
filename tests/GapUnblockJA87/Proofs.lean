import GapUnblockJA87.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA87.Proofs
open GapUnblockJA87 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ S _ _ I _ x s h; exact h s⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ S _ _ I _ x A hA p q s hs t ht
  rw [hA, Set.mem_ofPred_eq, map_sub, sub_eq_zero, hs, ht]⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ S _ _ I _ x p q s hs t ht; rw [map_mul, hs, ht]⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro I _ R _ S _ _ T _ _ _ J _ N _ x y z a b hT hx hy ha hb
  have : IsScalarTower R S T := hT
  have hS : ∀ s, algebraMap S T s ∈ (MvPolynomial.aeval (R := R) z).range := fun s => by
    obtain ⟨p, rfl⟩ := hx s
    refine ⟨MvPolynomial.rename a p, ?_⟩
    have e : z ∘ a = algebraMap S T ∘ x := funext fun i => by
      rw [Function.comp_apply, Function.comp_apply]
      have := ha i 1; rwa [mul_one, ← Algebra.algebraMap_eq_smul_one] at this
    change MvPolynomial.aeval z (MvPolynomial.rename a p) = _
    rw [MvPolynomial.aeval_rename, e, MvPolynomial.aeval_algebraMap_apply]
  intro t
  obtain ⟨q, rfl⟩ := hy t
  change MvPolynomial.aeval y q ∈ (MvPolynomial.aeval (R := R) z).range
  induction q using MvPolynomial.induction_on with
  | C s => rw [MvPolynomial.aeval_C]; exact hS s
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X, ← hb]; exact mul_mem hp ⟨MvPolynomial.X (b j), MvPolynomial.aeval_X _ _⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ S _ _ x h s; exact ⟨MvPolynomial.X s, by rw [MvPolynomial.aeval_X, h]⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ S _ _ I _ x r hl h s
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r s
  refine ⟨MvPolynomial.C a * MvPolynomial.X i ^ n, ?_⟩
  have h1 : algebraMap R S r * x i = 1 := by rw [← Algebra.smul_def]; exact h i
  rw [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, ← ha, mul_assoc, ← mul_pow, h1, one_pow, mul_one]⟩

end GapUnblockJA87.Proofs
