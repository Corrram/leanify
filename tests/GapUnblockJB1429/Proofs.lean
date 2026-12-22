import GapUnblockJB1429.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1429.Proofs
open GapUnblockJB1429 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.ng
  let _ := z.ip
  let _ := z.cs
  exact z.M.commutant_commutant⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.ng
  let _ := z.ip
  let _ := z.cs
  exact z.M.coe_commutant⟩

end GapUnblockJB1429.Proofs
