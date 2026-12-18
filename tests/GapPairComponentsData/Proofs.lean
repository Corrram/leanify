import GapPairComponentsData.Article

namespace GapPairComponentsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro P
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro P
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro P
  exact inv_inv P.ε⟩

end GapPairComponentsData.Proofs
