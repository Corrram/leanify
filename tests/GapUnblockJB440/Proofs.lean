import GapUnblockJB440.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB440.Proofs
open GapUnblockJB440 Leanify.Types

attribute [local instance] JBMulDomainOf.act
attribute [local instance] JBAddDomainOf.act
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ p
  exact ⟨⟨p.s,p.fund⟩⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ p
  let := p.countable
  let := p.meas
  let := p.inv
  unfold MeasureTheory.addCovolume
  split
  · rename_i h
    exact p.fund.measure_eq (Exists.choose_spec (show ∃ s, MeasureTheory.IsAddFundamentalDomain G s p.μ from h.1)) |>.symm
  · rename_i h
    exact (h ⟨⟨p.s,p.fund⟩⟩).elim⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ p
  let := p.valid
  exact MeasureTheory.IsAddFundamentalDomain.addProjection_respects_measure_apply p.ν p.d.fund p.hU⟩

end GapUnblockJB440.Proofs
