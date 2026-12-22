import GapQuaternionGeneratorExchange.Article

namespace GapQuaternionGeneratorExchange.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ q
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ q
  exact congrArg (fun z => (⟨q.1,q.2.1,z⟩ : AnticommutingQuaternion R)) ((QuaternionAlgebra.swapEquiv q.1 q.2.1).symm_apply_apply q.2.2)⟩

end GapQuaternionGeneratorExchange.Proofs
