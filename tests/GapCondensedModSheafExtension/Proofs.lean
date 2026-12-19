import GapCondensedModSheafExtension.Article

namespace GapCondensedModSheafExtension.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro S
  exact ⟨(Condensed.StoneanCompHaus.equivalence (ModuleCat.{1} (ULift.{1} ℤ))).unitIso.app S⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro S
  exact ⟨(Condensed.ProfiniteCompHaus.equivalence (ModuleCat.{1} (ULift.{1} ℤ))).unitIso.app S⟩⟩

end GapCondensedModSheafExtension.Proofs
