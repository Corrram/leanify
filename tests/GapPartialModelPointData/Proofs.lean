import GapPartialModelPointData.Article

namespace GapPartialModelPointData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ f
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ p A h x hx
  subst x
  exact (h _).mpr (p.1.toEquiv p.2).property⟩

end GapPartialModelPointData.Proofs
