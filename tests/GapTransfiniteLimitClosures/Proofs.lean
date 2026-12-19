import GapTransfiniteLimitClosures.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTransfiniteLimitClosures.Proofs
open GapTransfiniteLimitClosures Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.lin
  let _ := A.bot
  let _ := A.succ
  let _ := A.wf
  exact A.P.le_strictLimitsClosureIter (fun i => (A.D i : Type)) A.b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.lin
  let _ := A.bot
  let _ := A.succ
  let _ := A.wf
  exact A.P.strictLimitsClosureIter_le_limitsClosure (fun i => (A.D i : Type)) A.b⟩

end GapTransfiniteLimitClosures.Proofs
