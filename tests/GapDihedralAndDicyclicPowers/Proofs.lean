import GapDihedralAndDicyclicPowers.Article

namespace GapDihedralAndDicyclicPowers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  simp only [DihedralGroup.sr_mul_r, zero_add]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  simp only [QuaternionGroup.xa_mul_a, zero_add]⟩

end GapDihedralAndDicyclicPowers.Proofs
