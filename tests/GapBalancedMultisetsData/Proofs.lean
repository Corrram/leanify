import GapBalancedMultisetsData.Article

namespace GapBalancedMultisetsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X p
  exact_mod_cast p.2.1.property.trans p.2.2.property.symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X p
  rfl⟩

end GapBalancedMultisetsData.Proofs
