import GapNormalizationChoices.Article

namespace GapNormalizationChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ m
  exact m.star_involutive⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ m
  exact m.star_involutive⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ m
  exact m.star_involutive⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X m a
  exact m.isIdempotentElem a⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ d
  exact map_zero d.deriv⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X _ m
  exact congrArg (fun u : Xˣ => (u : X)) m.normUnit_zero⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X _ m
  exact congrArg (fun u : Xˣ => (u : X)) m.normUnit_zero⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro X _ m
  let _ := m
  exact m.normalize_gcd⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro X _ m
  let _ := m
  exact m.normalize_gcd⟩

end GapNormalizationChoices.Proofs
