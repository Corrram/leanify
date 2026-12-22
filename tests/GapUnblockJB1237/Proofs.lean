import GapUnblockJB1237.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1237.Proofs
open GapUnblockJB1237 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact lp.norm_holderL_le (E := fun _ : z.I => E) (F := fun _ : z.I => E) (G := fun _ : z.I => ℝ) (p := 2) (q := 2) 1 z.B z.hb⟩

end GapUnblockJB1237.Proofs
