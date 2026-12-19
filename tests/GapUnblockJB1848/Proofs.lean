import GapUnblockJB1848.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1848.Proofs
open GapUnblockJB1848 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact WithTop.untopA_eq_untop z.hx⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  classical
  exact WithTop.subtypeOrderIso.apply_symm_apply _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  obtain ⟨a, h, _, _⟩ := z
  cases a with
  | top => exact False.elim (h rfl)
  | coe => rfl⟩

end GapUnblockJB1848.Proofs
