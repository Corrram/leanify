import GapUnblockJB1192.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1192.Proofs
open GapUnblockJB1192 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ z
  let _ := z.m
  let _ := z.b
  let _ := z.loc
  exact RealRMK.integral_rieszMeasure z.L z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ z
  let _ := z.m
  let _ := z.b
  let _ := z.loc
  exact RealRMK.regular_rieszMeasure z.L⟩

end GapUnblockJB1192.Proofs
