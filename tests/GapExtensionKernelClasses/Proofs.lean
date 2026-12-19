import GapExtensionKernelClasses.Article

namespace GapExtensionKernelClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P x _ y _ hy
  rw [hy]
  exact x.2.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P x _
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A _ _ P x _
  rfl⟩

end GapExtensionKernelClasses.Proofs
