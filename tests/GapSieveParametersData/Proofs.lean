import GapSieveParametersData.Article

namespace GapSieveParametersData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro s
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero s.prodPrimes_squarefree.ne_zero)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro s
  exact Nat.cast_nonneg _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro s
  exact s.nu_mult.map_one⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro s
  exact s.weights_nonneg 1⟩

end GapSieveParametersData.Proofs
