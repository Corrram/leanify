import GapRankOneFreeWords.Article

namespace GapRankOneFreeWords.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact FreeGroup.equivIntOfUnique.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact FreeAddGroup.addEquivIntOfUnique.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  exact (FreeAbelianGroup.uniqueEquiv Unit).symm_apply_apply x⟩

end GapRankOneFreeWords.Proofs
