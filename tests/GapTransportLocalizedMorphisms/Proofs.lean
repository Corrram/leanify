import GapTransportLocalizedMorphisms.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTransportLocalizedMorphisms.Proofs
open GapTransportLocalizedMorphisms Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  let _ := A.src
  let _ := A.tgt
  exact congrArg (fun f => { A with f := f }) ((CategoryTheory.Localization.homEquiv A.W A.L A.M (X := A.X) (Y := A.Y)).left_inv A.f)⟩

end GapTransportLocalizedMorphisms.Proofs
