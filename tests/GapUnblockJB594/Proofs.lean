import GapUnblockJB594.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB594.Proofs
open GapUnblockJB594 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let _ := p.grp
  let _ := p.top
  let _ := p.tg
  let _ := p.lc
  let _ := p.meas
  let _ := p.borelG
  let _ := p.hμ
  exact congrArg (fun x : NNReal => (x : ℝ)) (MeasureTheory.Measure.addModularCharacterFun_eq_addHaarScalarFactor p.μ p.g)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let _ := p.grp
  let _ := p.top
  let _ := p.tg
  let _ := p.lc
  let _ := p.meas
  let _ := p.borelG
  let _ := p.hμ
  exact MeasureTheory.Measure.addHaarScalarFactor_self p.μ⟩

end GapUnblockJB594.Proofs
