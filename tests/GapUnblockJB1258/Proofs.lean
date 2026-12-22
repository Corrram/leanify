import GapUnblockJB1258.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1258.Proofs
open GapUnblockJB1258 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.fd
  have h := z.h.torsion
  exact congrArg (fun T => T z.x z.v z.v) h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.fd
  exact z.h.torsion⟩

end GapUnblockJB1258.Proofs
