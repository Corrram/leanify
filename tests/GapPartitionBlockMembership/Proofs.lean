import GapPartitionBlockMembership.Article

namespace GapPartitionBlockMembership.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,d,s,P⟩
  classical
  intro x
  exact ⟨P.mem_part_self.mpr x.2, P.equivSigmaParts.symm_apply_apply x⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,r,s⟩
  classical
  intro x y
  rw [Finpartition.mem_part_ofSetSetoid_iff_rel]
  simp [x.2,y.2]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,f,r⟩
  classical
  intro x y
  simp [Finpartition.ofSetoid, Finpartition.mem_part_ofSetSetoid_iff_rel]⟩

end GapPartitionBlockMembership.Proofs
