import GapUnblockJB312.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB312.Proofs
open GapUnblockJB312 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro ⟨s,n,p⟩
  exact congrArg (fun q => (⟨s,n,q⟩ : JBShortSegalPathOf)) (congrFun (s.2.2.spine_spineToSimplex n.val (Nat.le_of_lt_succ n.isLt)) p)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro ⟨s,n,x⟩
  exact congrArg (fun q => (⟨s,n,q⟩ : JBShortSegalSimplexOf)) (congrFun (s.2.2.spineToSimplex_spine n.val (Nat.le_of_lt_succ n.isLt)) x)⟩

end GapUnblockJB312.Proofs
