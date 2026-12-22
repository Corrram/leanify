import GapUnblockJB234.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB234.Proofs
open GapUnblockJB234 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R
  let := R.cat
  let := R.w
  let := R.v
  let := R.ord
  let := R.bot
  let := R.succ
  let := R.wf
  exact R.r.nonempty_unique R.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R
  let := R.cat
  let := R.w
  let := R.v
  let := R.ord
  let := R.bot
  let := R.succ
  let := R.wf
  exact R.r.op.nonempty_unique R.f.op⟩

end GapUnblockJB234.Proofs
