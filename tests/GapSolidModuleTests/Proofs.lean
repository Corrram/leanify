import GapSolidModuleTests.Article

namespace GapSolidModuleTests.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,S⟩
  intro h
  exact (CategoryTheory.isIso_iff_bijective _).mp (h.isIso_solidification_map S)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro S
  exact IsLimit.lift_self _⟩

end GapSolidModuleTests.Proofs
