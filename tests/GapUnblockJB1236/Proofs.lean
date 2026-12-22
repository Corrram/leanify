import GapUnblockJB1236.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1236.Proofs
open GapUnblockJB1236 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact lp.norm_dualPairing (E := fun _ : z.I => E) (F := fun _ : z.I => E) (p := 2) (q := 2) z.B z.hb⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact lp.norm_mapCLM_le (E := fun _ : z.I => E) (F := fun _ : z.I => E) 2 z.T z.K.2 z.ht⟩

end GapUnblockJB1236.Proofs
