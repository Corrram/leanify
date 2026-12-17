import GapUnblockJA88.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA88.Proofs
open GapUnblockJA88 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ I _ J _ f a i j p x h hp hf
  rw [hp, hf, MvPolynomial.pderiv_X_of_ne (Ne.symm h), map_zero]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ I _ J _ f a d i j h x hd hf
  let := Fintype.ofFinite J; let := Classical.decEq J
  rw [hd, Matrix.det_zero_of_column_eq h fun k => by rw [Matrix.of_apply, Matrix.of_apply, hf], map_zero]⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ I _ J _ f a i h
  let := Classical.decEq J
  let := Fintype.ofFinite J
  have : Subsingleton J := ⟨fun a b => (h a).trans (h b).symm⟩
  exact Matrix.det_eq_elem_of_subsingleton _ i⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ I _ A p q C hC D hD E hE h e he
  classical
  obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ((hE e).1 he)
  rw [MvPolynomial.coeff_mul]
  refine sum_mem fun y _ => mul_mem ?_ ?_
  · by_cases h0 : p.coeff y.1 = 0
    · rw [h0]; exact zero_mem A
    · exact h.1 _ ((hC _).2 (MvPolynomial.coeff_mem_coeffs _ h0))
  · by_cases h0 : q.coeff y.2 = 0
    · rw [h0]; exact zero_mem A
    · exact h.2 _ ((hD _).2 (MvPolynomial.coeff_mem_coeffs _ h0))⟩

end GapUnblockJA88.Proofs
