import GapRootQuotientGenerators.Article

namespace GapRootQuotientGenerators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,f,g,⟨h⟩⟩
  exact AdjoinRoot.algHomOfDvd_root f g h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,f,g,⟨h⟩⟩
  exact AdjoinRoot.algEquivOfAssociated_root f g h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,f,g,⟨h⟩⟩
  exact AdjoinRoot.algEquivOfEq_root f g h⟩

end GapRootQuotientGenerators.Proofs
