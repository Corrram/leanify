import GapAlgebraSystems.Article

/-! # Bimodules, presentations and root pairings -/

namespace GapAlgebraSystems.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro R _ _ x a rfl
  exact IsLocalRing.residue_eq_zero_iff x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ b
  exact ⟨b.1.mon⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ b
  exact ⟨b.2.1.mon⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro R _ M _ _ p D s _ rfl
  exact p.toSolution.surjective_π_iff_span_eq_top.mp p.toIsPresentation.surjective_π⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro R _ M _ _ p D s h rfl
  exact Eq.symm h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro K _ V _ _ P Q f _ x y h
  exact f.2.2.weightEquiv.injective h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro K _ V _ _ P f _ x y h
  exact f.2.weightEquiv.injective h⟩

end GapAlgebraSystems.Proofs
