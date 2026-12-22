import GapQuotientRelations.Article

namespace GapQuotientRelations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, M, s, p, n, r, x⟩ h
  exact (FirstOrder.Language.relMap_quotient_mk' s r x).mpr h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, M, s, p, n, r, x⟩ h
  exact (FirstOrder.Language.relMap_quotient_mk' s r x).mp h⟩

end GapQuotientRelations.Proofs
