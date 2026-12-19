import GapTaggedRangeBijections.Article

namespace GapTaggedRangeBijections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,x⟩
  exact (Equiv.Set.rangeInl A B).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,x⟩
  exact (Equiv.Set.rangeInr A B).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,x⟩
  exact ((Equiv.sumIsLeft (α := A) (β := B))).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A,B,x⟩
  exact ((Equiv.sumIsRight (α := A) (β := B))).symm_apply_apply x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨A,B,p,x⟩
  exact ((Equiv.subtypeSum (p := p))).symm_apply_apply x⟩

end GapTaggedRangeBijections.Proofs
