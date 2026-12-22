import GapOppositeMonoidAlgebras.Article

namespace GapOppositeMonoidAlgebras.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ R _ d
  exact MonoidAlgebra.opRingEquiv.symm_apply_apply d⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ R _ d
  exact AddMonoidAlgebra.opRingEquiv.symm_apply_apply d⟩

end GapOppositeMonoidAlgebras.Proofs
