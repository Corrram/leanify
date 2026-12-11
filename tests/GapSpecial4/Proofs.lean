import GapSpecial4.Article

/-! # Proofs of the claims of `article.tex`

Each claim is a lemma of Mathlib about its function, read at the real or complex numbers.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpecial4.Proofs
open GapSpecial4 Leanify

theorem proof0 : obligation0 := ⟨True.intro, fun z w => jacobiTheta₂_neg_left z w⟩
theorem proof1 : obligation1 := ⟨True.intro, fun z w a ha => by
  subst ha; exact jacobiTheta₂'_neg_left z w⟩
theorem proof2 : obligation2 := ⟨True.intro, fun u v => Complex.betaIntegral_symm u v⟩
theorem proof3 : obligation3 := ⟨True.intro, fun s => by
  simp [Complex.partialGamma]⟩
theorem proof4 : obligation4 := ⟨True.intro, fun z hz => by
  simpa using Complex.integerComplement.ne_zero hz⟩
theorem proof5 : obligation5 := ⟨True.intro, fun a b c => by
  simp⟩
theorem proof6 : obligation6 := ⟨True.intro, fun _ hx => expNegInvGlue.zero_of_nonpos hx⟩
theorem proof7 : obligation7 := ⟨fun _ => ⟨Prelude.isInt_zero, le_refl _⟩, fun _ => by
  simp [Special.sqrtTwoAddSeries, Real.sqrtTwoAddSeries]⟩

end GapSpecial4.Proofs
