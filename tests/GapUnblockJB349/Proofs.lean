import GapUnblockJB349.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB349.Proofs
open GapUnblockJB349 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  exact (JBLineBasisOf p).2.2.span_eq⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  exact (JBFiniteBasisChoiceOf p).2.2.flag_zero⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact (JBFiniteRankChoiceOf p).2.2.flag_zero⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  exact p.2.2.mem_toFlag.mpr ⟨0,p.2.2.flag_zero⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ p
  exact p.2.2.mem_toFlag.mpr ⟨Fin.last _,p.2.2.flag_last⟩⟩

end GapUnblockJB349.Proofs
