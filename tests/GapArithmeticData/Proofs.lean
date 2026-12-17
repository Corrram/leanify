import GapArithmeticData.Article

/-! # Conjugation and the canonical maps to completions and localizations -/

namespace GapArithmeticData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro R _ ⟨a,b,c,q⟩ p rfl
  simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R _ M _ _ s ⟨I, u⟩ hu ⟨J, v⟩ hv x ⟨hx, hy⟩
  have h : I = J := SetLike.coe_injective (hu.trans hv.symm)
  subst J
  exact congrArg (Sigma.mk I) (hx.symm.trans hy)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ M _ _ s _ ⟨I, u⟩ hu ⟨J, v⟩ hv x ⟨hx, hy⟩
  have h : I = J := SetLike.coe_injective (hu.trans hv.symm)
  subst J
  exact congrArg (Sigma.mk I) (hx.symm.trans hy)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ s _ u hu x hx
  let prime := u.1.property
  have h : u.1.val = s := SetLike.coe_injective hu
  rw [← h, ← hx]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime u.1.val) u.1.val x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro M _ s _ u hu x hs hx
  let ore := Classical.choice u.1.property
  change (u.1.val : Set M) = s at hu
  subst s
  change IsUnit u.2
  rw [← hx]
  exact OreLocalization.numerator_isUnit (⟨x, hs⟩ : u.1.val)⟩

end GapArithmeticData.Proofs
