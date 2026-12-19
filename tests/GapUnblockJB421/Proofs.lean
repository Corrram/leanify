import GapUnblockJB421.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB421.Proofs
open GapUnblockJB421 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  exact (JBVFinsetBasisOf p).2.2.span_eq⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  exact (JBVCoercedBasisOf p).2.2.linearIndependent⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact (JBVEqualIsomOf p).2.2.surjective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  exact (JBVEqualIsomOf p).2.2.surjective⟩

end GapUnblockJB421.Proofs
