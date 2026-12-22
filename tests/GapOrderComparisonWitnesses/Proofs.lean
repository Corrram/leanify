import GapOrderComparisonWitnesses.Article

namespace GapOrderComparisonWitnesses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,r,B,s⟩
  intro u v
  cases InitialSeg.total r s with
  | inl f => exact f.injective
  | inr g => exact g.injective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,r,B,s⟩
  intro u v
  cases PrincipalSeg.trichotomy r s with
  | inl f => exact f.lt_top
  | inr w =>
    cases w with
    | inl e => exact e.bijective
    | inr g => exact g.lt_top⟩

end GapOrderComparisonWitnesses.Proofs
