import GapAddCongruenceChains.Article

namespace GapAddCongruenceChains.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ x
  apply congrArg (Sigma.mk x.1)
  apply AddCon.mapOfSurjective_eq_mapGen⟩

end GapAddCongruenceChains.Proofs
