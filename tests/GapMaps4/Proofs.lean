import GapMaps4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMaps4.Proofs
open GapMaps4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ X _ _ _ x; rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro A _ _ _ _ a; rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X M _ f t x hx; exact Set.mulIndicator_of_mem hx f⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X M _ f t x hx; exact Set.indicator_of_mem hx f⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ E _ _ f x h; exact h x⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro K _ E _ _ f A h; exact fun x _ => h x⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro K _ E _ _ f t x _
  apply derivWithin_zero_of_not_accPt
  have key : ∀ s : Set K, (∀ q, q ∉ s) → ¬AccPt x (Filter.principal s) := by
    intro s hs h; have : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr hs
    subst this; rw [AccPt, Filter.principal_empty, inf_bot_eq] at h; exact (Filter.neBot_iff.mp h) rfl
  exact key _ (fun q hq => hq trivial)⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro K _ E _ _ f d x _; rfl⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro K _ E _ _ F _ _ f A h; exact h.differentiableOn⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro I K _ V _ _ v h i; exact h.ne_zero i⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro I K _ V _ _ v J h; exact h.comp _ Subtype.val_injective⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro I L _ x _ i j _; exact inf_le_left⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro M _ a b h; exact h.eq⟩
end GapMaps4.Proofs
