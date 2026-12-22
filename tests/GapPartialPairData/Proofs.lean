import GapPartialPairData.Article

namespace GapPartialPairData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro p
  exact p.2.2.1.inv _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,e,x,y⟩
  exact e.symm_apply_eq.trans eq_comm⟩

end GapPartialPairData.Proofs
