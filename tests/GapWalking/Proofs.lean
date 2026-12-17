import GapWalking.Article

/-! # Morphisms in finite index categories -/

namespace GapWalking.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

private theorem parallelSource (X Y : WParallel) (f : X ⟶ Y) : X ≠ Y → X = WParallelSource := by
  intro h; change WalkingParallelPairHom X Y at f
  cases f <;> first | rfl | exact False.elim (h rfl)

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y f; exact parallelSource X Y f⟩

private theorem parallelTarget (X Y : WParallel) (f : X ⟶ Y) : X ≠ Y → Y = WParallelTarget := by
  intro h; change WalkingParallelPairHom X Y at f
  cases f <;> first | rfl | exact False.elim (h rfl)

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X Y f; exact parallelTarget X Y f⟩

private theorem parallelMono (X Y : WParallel) (f : X ⟶ Y) : MonoOf f := by
  constructor; intro Z g h e
  change WalkingParallelPairHom Z X at g h
  change WalkingParallelPairHom X Y at f
  cases f <;> cases g <;> cases h <;> first | rfl | cases e

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X Y f; exact parallelMono X Y f⟩

private theorem pairEqual (X Y : WPair) (f : X ⟶ Y) : X = Y := by
  exact Discrete.ext (Discrete.eq_of_hom f)

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X Y f; exact pairEqual X Y f⟩

private theorem pairIso (X Y : WPair) (f : X ⟶ Y) : IsIsoOf f := by
  change IsIso f; infer_instance

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X Y f; exact pairIso X Y f⟩

private theorem spanApex (X Y : WSpan) (f : X ⟶ Y) : X ≠ Y → X = WSpanSource := by
  intro h; change WidePushoutShape.Hom X Y at f
  cases f <;> first | rfl | exact False.elim (h rfl)

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X Y f; exact spanApex X Y f⟩

private theorem cospanApex (X Y : WCospan) (f : X ⟶ Y) : X ≠ Y → Y = WCospanTarget := by
  intro h; change WidePullbackShape.Hom X Y at f
  cases f <;> first | rfl | exact False.elim (h rfl)

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X Y f; exact cospanApex X Y f⟩

private theorem reflexiveIso (X Y : WReflexive) (f : X ⟶ Y) : IsIsoOf f → X = Y := by
  intro h; obtain ⟨g, h₁, h₂⟩ := h.out
  change WalkingReflexivePair.Hom Y X at g
  change WalkingReflexivePair.Hom X Y at f
  cases f <;> cases g <;> first | rfl | (cases h₁ <;> cases h₂)

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X Y f; exact reflexiveIso X Y f⟩

private theorem walkingIso (X Y : WIsom) (f : X ⟶ Y) : IsIsoOf f := by
  exact ⟨⟨⟨⟩, rfl, rfl⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X Y f; exact walkingIso X Y f⟩

private theorem spanThin (X Y : WSpan) (f g : X ⟶ Y) : f = g := by
  exact Subsingleton.elim _ _

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X Y f g; exact spanThin X Y f g⟩

private theorem cospanThin (X Y : WCospan) (f g : X ⟶ Y) : f = g := by
  exact Subsingleton.elim _ _

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X Y f g; exact cospanThin X Y f g⟩

private theorem isoThin (X Y : WIsom) (f g : X ⟶ Y) : f = g := by
  exact Subsingleton.elim _ _

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X Y f g; exact isoThin X Y f g⟩

end GapWalking.Proofs
