import GapUnblockJB476.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB476.Proofs
open GapUnblockJB476 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  exact congrArg (fun x => (⟨p.M,x⟩ : JBModuleEntryOf R)) (p.s.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one p.w p.v p.h p.b)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  exact congrArg (fun x => (⟨p.M,x⟩ : JBModuleEntryOf R)) (p.s.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero p.w p.v p.h p.b)⟩

end GapUnblockJB476.Proofs
