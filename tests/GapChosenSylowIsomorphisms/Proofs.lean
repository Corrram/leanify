import GapChosenSylowIsomorphisms.Article

namespace GapChosenSylowIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ x
  let : Fact x.1.1.Prime := ⟨x.1.2⟩
  exact congrArg (fun y : x.2.1.1 => (⟨x.1,x.2.1,y⟩ : MarkedSylowTransport G)) ((Sylow.equiv x.2.1.1 x.2.1.2).symm_apply_apply x.2.2)⟩

end GapChosenSylowIsomorphisms.Proofs
