import GapIndexedRecords.Article

namespace GapIndexedRecords.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  classical
  exact congrArg (Sigma.mk x.1) (List.keys_kreplace x.2.2.1.1 x.2.2.1.2 x.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x
  classical
  exact List.nodupKeys_dedupKeys x.2.2.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro x
  rfl⟩

end GapIndexedRecords.Proofs
