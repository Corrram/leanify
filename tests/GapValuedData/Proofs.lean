import GapValuedData.Article

/-! # Invariant subsets, fractions and valuations -/

namespace GapValuedData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro G _ X _ A ⟨B, rfl⟩ x
  exact ⟨fun h => SubMulAction.subset_closure h, fun h => SubMulAction.closure_le.2 le_rfl h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro G _ X _ A ⟨B, rfl⟩ x
  exact ⟨fun h => SubAddAction.subset_closure h, fun h => SubAddAction.closure_le.2 le_rfl h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ ⟨a,b,u⟩ v rfl
  simp⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro R _ _ u x y ⟨hx, hy⟩
  exact IsFractionRing.injective R (FractionRing R) (hx.trans hy.symm)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro M _ s _ u hu x hs hx
  let ore := Classical.choice u.1.property
  change (u.1.val : Set M) = s at hu
  subst s
  change IsAddUnit u.2
  rw [← hx]
  exact AddOreLocalization.numerator_isAddUnit (⟨x, hs⟩ : u.1.val)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ G _ v _ u _ x hx
  rw [← hx]
  exact (WithVal.equiv u.1).apply_symm_apply x⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ G _ v _ u hv x hx
  change MonoidWithZeroHom.ValueGroup₀.embedding u.2 = v x
  rw [← hx]
  exact (MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ x).trans (congrFun hv x)⟩

end GapValuedData.Proofs
