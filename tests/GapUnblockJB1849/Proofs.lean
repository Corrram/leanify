import GapUnblockJB1849.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1849.Proofs
open GapUnblockJB1849 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact WithBot.unbotA_eq_unbot z.hy⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  classical
  exact WithBot.subtypeOrderIso.apply_symm_apply _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  obtain ⟨_, _, a, h⟩ := z
  cases a with
  | bot => exact False.elim (h rfl)
  | coe => rfl⟩

end GapUnblockJB1849.Proofs
