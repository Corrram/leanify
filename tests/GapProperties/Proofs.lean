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

end GapProperties.Proofs
