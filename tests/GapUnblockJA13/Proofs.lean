import GapUnblockJA13.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA13.Proofs
open GapUnblockJA13 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro R _ M _ _ x y m n ⟨rfl, rfl⟩; simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro R _ M _ _ x y r s ⟨rfl, rfl⟩; rfl⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro R _ M _ _ x y r m ⟨rfl, rfl⟩; simp [TrivSqZeroExt.snd_mul]⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro R _ S _ _ x y v w ⟨rfl, rfl⟩; exact (map_add _ _ _).symm⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro R _ S _ _ x v rfl; exact (map_neg _ _).symm⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro K _ V _ _ v p ⟨h, rfl⟩; rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self v⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro K _ V _ _ v w c p ⟨rfl, hc, h, rfl⟩
  exact ⟨smul_ne_zero hc h, (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c⁻¹, inv_smul_smul₀ hc v⟩⟩⟩

end GapUnblockJA13.Proofs
