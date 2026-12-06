import GapProperties.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapProperties.Proofs
open GapProperties Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ _ n hn; exact Polynomial.cyclotomic'.monic _ R⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ n hn _; exact Polynomial.cyclotomic'.monic _ R⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ _ f; exact Polynomial.content_primPart f⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ _ f; exact Polynomial.isPrimitive_primPart f⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ _ _ _ a b hb; subst hb; exact UniqueFactorizationMonoid.radical_radical⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ Y _ _ f a ha x; subst ha; exact Function.argmin_le f x⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro G _ X _ g x h; show ((MulAction.period g x : ℕ) : ℝ) = 1; rw [MulAction.period_eq_one_iff.mpr h]; norm_num⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ Y f A a ha c hc; subst hc; exact Function.invFunOn_eq ⟨a, ha, rfl⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ _ _ x y; obtain ⟨c, hc⟩ := IsBezout.gcd_dvd_left (x := x) (y := y); exact ⟨c, by rw [mul_comm]; exact hc⟩⟩
end GapProperties.Proofs
