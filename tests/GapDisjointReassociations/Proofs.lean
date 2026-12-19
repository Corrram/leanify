import GapDisjointReassociations.Article

namespace GapDisjointReassociations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,x⟩
  exact (Equiv.sumComm A B).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,C,x⟩
  exact (Equiv.sumAssoc A B C).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,C,D,x⟩
  exact (Equiv.sumSumSumComm A B C D).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A,x⟩
  exact (Equiv.sumEmpty A Empty).symm_apply_apply x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨A,x⟩
  exact (Equiv.emptySum Empty A).symm_apply_apply x⟩

end GapDisjointReassociations.Proofs
