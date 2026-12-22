import GapSchemeImmersionDomains.Article

namespace GapSchemeImmersionDomains.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,h,k⟩
  have := h
  have := k
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,U,h⟩
  rfl⟩

end GapSchemeImmersionDomains.Proofs
