import VerbPhrases.Article

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace VerbPhrases.Proofs
open VerbPhrases Leanify.Types CategoryTheory

/- curves -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ _ _ K _ _ _ W h h'
  exact h.badReduction.ne h'.goodReduction⟩

/- representations -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ K _ V _ _ r g v _ ⟨ρ, e, h⟩
  rw [← e, Representation.isTrivial_def ρ]; rfl⟩

/- conjugates -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ a b h h'
  exact h h'.symm⟩

/- cusps -/
theorem bounded {f : ℂ → ℂ} (h : JBZeroAtImInftyOf f) : JBBoundedAtImInftyOf f :=
  UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty h
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro f h
  exact bounded h⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro f g h
  exact bounded h.1⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro f g h
  exact bounded h.2⟩

/- sites -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ K _ L _ J h e
  exact h.2 (e ▸ h.1)⟩

/- isomorphisms -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro C _ K hK L _ h e
  exact h (e ▸ hK.2)⟩

end VerbPhrases.Proofs
