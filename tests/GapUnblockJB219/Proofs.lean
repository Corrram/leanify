import GapUnblockJB219.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB219.Proofs
open GapUnblockJB219 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro i
  exact Nat.cast_one⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact congrArg (fun x => (⟨p.1,x⟩ : JBFormalAddressOf)) (List.reverse_reverse (show List p.1.Idx from p.2))⟩

end GapUnblockJB219.Proofs
