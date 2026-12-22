import GapGroupChainConditions.Article

namespace GapGroupChainConditions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G, A, a, x⟩ h
  exact groupHomology.isCycle₁_of_mem_cycles₁ (k := ℤ) x (groupHomology.mem_cycles₁_of_mem_boundaries₁ (A := Rep.ofDistribMulAction ℤ G A) x h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G, A, a, x⟩ h
  exact groupHomology.isCycle₂_of_mem_cycles₂ (k := ℤ) x (groupHomology.mem_cycles₂_of_mem_boundaries₂ (A := Rep.ofDistribMulAction ℤ G A) x h)⟩

end GapGroupChainConditions.Proofs
