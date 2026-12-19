import GapSequenceAndVectorSteps.Article

namespace GapSequenceAndVectorSteps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,v⟩
  refine ⟨v.toList_length.symm, ?_⟩
  induction v using List.Vector.inductionOn with
  | nil => rfl
  | cons ih => exact congrArg Nat.succ ih⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨s,f,g⟩
  cases s <;> rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨l,r,a,i⟩
  rfl⟩

end GapSequenceAndVectorSteps.Proofs
