import GapLimitStages.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLimitStages.Proofs
open GapLimitStages Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S h
  let _ := S.order
  let _ : S.F.IsWellOrderContinuous := h
  exact ⟨S.F.isColimitOfIsWellOrderContinuous S.m S.hm⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let _ := S.order
  let _ := S.cont
  exact (S.F.isColimitOfIsWellOrderContinuous S.m S.hm).fac S.cocone S.j⟩

end GapLimitStages.Proofs
