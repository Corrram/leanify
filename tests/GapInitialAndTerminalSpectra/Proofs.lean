import GapInitialAndTerminalSpectra.Article

namespace GapInitialAndTerminalSpectra.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  exact fun g => specZIsTerminal.hom_ext g _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,f⟩
  exact specULiftZIsTerminal.hom_ext _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X
  exact fun g => specPUnitIsInitial.hom_ext g _⟩

end GapInitialAndTerminalSpectra.Proofs
