import GapRepresentationData.Article

/-! # Representations, actions and orbit sets -/

namespace GapRepresentationData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ _ X
  exact X.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro G _ X f _ ⟨Y, x⟩ h rfl
  change Y = X at h
  subst Y
  exact ⟨x, rfl, rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ G _ X f _ ⟨Y, x⟩ h rfl
  change Y = X at h
  subst Y
  exact ⟨x, rfl, rfl⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro R _ G _ X S _ x _ ⟨a, rfl, ha⟩
  refine ⟨-a, rfl, ?_⟩
  rw [map_neg]
  exact S.2.toSubmodule.neg_mem ha⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro R _ _ _ G _ X f _ ⟨Y, x⟩ h rfl
  change Y = X at h
  subst Y
  exact ⟨x, rfl, rfl⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ _ _ G _ X Y e _
  rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro G _ x C rfl
  exact ConjClasses.mem_carrier_mk⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro G _ x C rfl
  exact AddConjClasses.mem_carrier_mk⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro G _ X _ q x h
  exact AddAction.orbitRel.Quotient.mem_orbit.mpr h⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro M _ a b x y ⟨rfl, rfl⟩
  rfl⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  rintro M _ f x y ⟨e, rfl⟩
  exact map_mul e x y⟩

end GapRepresentationData.Proofs
