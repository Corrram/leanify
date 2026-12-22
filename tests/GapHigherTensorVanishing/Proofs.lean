import GapHigherTensorVanishing.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHigherTensorVanishing.Proofs
open GapHigherTensorVanishing Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S u
  let := S.m
  let := S.a
  let := S.p
  exact CategoryTheory.isZero_Tor'_succ_of_projective C S.X S.Y S.n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h S u
  let := S.m
  let := S.a
  let := S.p
  exact CategoryTheory.isZero_Tor_succ_of_projective C S.X S.Y S.n⟩

end GapHigherTensorVanishing.Proofs
