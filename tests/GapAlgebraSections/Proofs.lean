import GapAlgebraSections.Article

namespace GapAlgebraSections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro R _ u x y ⟨rfl,h⟩
  exact PrimeSpectrum.toPiLocalization_injective R h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R _ u x y ⟨rfl,h⟩
  exact MaximalSpectrum.toPiLocalization_injective R h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ d s ⟨rfl,h⟩
  change (PrimeSpectrum.ConstructibleSetData.toSet {d}).Nonempty
  simpa [PrimeSpectrum.ConstructibleSetData.toSet] using h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro R _ a b rfl
  exact a.property⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro G _ N _ S s _ u _ x rfl
  exact s.2.rightInverse_rightHom x⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro G _ N _ S s _ u _ x rfl
  exact s.2.rightInverse_rightHom x⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro L _ x
  exact lie_self (x : L)⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro R _ L _ _ ⟨i,x⟩
  exact congrArg (Sigma.mk i) (neg_neg x)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro R _ L _ _ ⟨i,x⟩
  exact congrArg (Sigma.mk i) (neg_neg x)⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro R _ L _ _ ⟨i,m,x⟩
  exact congrArg (fun y => (⟨i,m,y⟩ : VaryingVertex R L)) (neg_neg x)⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro R _ L _ _ x
  exact neg_neg x⟩

end GapAlgebraSections.Proofs
