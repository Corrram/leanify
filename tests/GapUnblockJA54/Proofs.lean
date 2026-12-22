import GapUnblockJA54.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA54.Proofs
open GapUnblockJA54 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro _ - _ - X u v ⟨rfl, rfl⟩; change ((u.length + v.length : ℕ) : ℝ) = _; push_cast; rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X u v w h
  have h' : FreeMagma.mul (u * v) w = FreeMagma.mul u (v * w) := h
  injection h' with h1
  have h1 := congrArg FreeMagma.length h1; have h2 := v.length_pos
  change u.length + v.length = u.length at h1; omega⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; subst_vars; exact (map_mul _ _ _).symm⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X M _ u v f _ rfl _ rfl; exact map_mul _ u v⟩

end GapUnblockJA54.Proofs
