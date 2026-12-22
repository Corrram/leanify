import GapRegularConjugateSums.Article

namespace GapRegularConjugateSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨c⟩,G,g,t,f,x⟩
  exact f.sumOfConjugatesEquivariant_apply G x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨c⟩,G,g,t,f,x⟩
  exact f.equivariantProjection_apply G x⟩

end GapRegularConjugateSums.Proofs
