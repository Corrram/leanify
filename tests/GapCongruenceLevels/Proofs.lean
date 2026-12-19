import GapCongruenceLevels.Article

namespace GapCongruenceLevels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro n
  let : NeZero n.val := ⟨n.property⟩
  exact CongruenceSubgroup.Gamma_is_cong_sub n.val⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro n
  let : NeZero n.val := ⟨n.property⟩
  exact CongruenceSubgroup.Gamma0_is_congruence n.val⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro n
  let : NeZero n.val := ⟨n.property⟩
  exact CongruenceSubgroup.Gamma1_is_congruence n.val⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro x h
  exact CongruenceSubgroup.Gamma1_mem'.mp h⟩

end GapCongruenceLevels.Proofs
