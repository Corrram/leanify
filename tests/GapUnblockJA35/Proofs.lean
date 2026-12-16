import GapUnblockJA35.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA35.Proofs
open GapUnblockJA35 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; exact ⟨1, by norm_num⟩, by
  unfold claim0; rintro R _ _ p q a b rfl ⟨rfl, rfl⟩; rw [Nat.floor_one]; exact SkewPolynomial.X_mul_monomial 0 a⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro R _ _ y z s t a ha b hb p; exact ⟨ha, fun _ => ⟨⟨ha, fun _ => hb⟩, fun _ => ha⟩⟩, by
  unfold claim1; rintro R _ _ p q a b m - n - c rfl ⟨rfl, rfl⟩; rw [SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial, ite_eq_left rfl]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; assumption, by
  unfold claim2; rintro _ ⟨n, rfl⟩ R _ _ p a rfl ⟨m, hm, e⟩
  obtain rfl : n = m := by exact_mod_cast e
  rw [Nat.floor_natCast]; exact SkewPolynomial.mem_support_iff.1 hm⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ _ p q h; exact SkewPolynomial.ext_iff.2 fun n => by simpa using h n ⟨n, rfl⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ _ a b σ h; simp only [h]; exact map_mul _ a b⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro K _ p q _ rfl; simp [Cubic.discr]⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro K _ a b c d x _ rfl; simp [Cubic.toPoly]⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro K _ x y z _ rfl; simp only [Cubic.discr]; ring⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro K _ W _ rfl; exact_mod_cast Polynomial.natDegree_cubic_le⟩

end GapUnblockJA35.Proofs
