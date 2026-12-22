import GapMonoidalModules.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMonoidalModules.Proofs
open GapMonoidalModules Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.tensor
  let _ := S.action
  let _ := S.monoid
  let _ := S.moduleObj
  exact ModObj.one_smul (M := S.M) S.X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let _ := S.tensor
  let _ := S.action
  let _ := S.monoid
  let _ := S.moduleObj
  exact AddModObj.zero_vadd (M := S.M) S.X⟩

end GapMonoidalModules.Proofs
