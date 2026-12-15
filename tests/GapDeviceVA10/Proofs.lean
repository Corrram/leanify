import GapDeviceVA10.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes (or about a scheme of Mathlib), so its
statement is Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVA10.Proofs
open GapDeviceVA10 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X x; infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X x; infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X x; infer_instance⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X Y f x h; have := h; infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X Y f x h; have := h; infer_instance⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X Y f h x z e; have := h; exact (AlgebraicGeometry.Scheme.Hom.isOpenEmbedding f).injective e⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X Y f x h; have := h; exact AlgebraicGeometry.Scheme.Hom.quasiFiniteAt f x⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X Y Z f y e h; have := h; subst e; infer_instance⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X Y Z f y _ h; have := h
  exact inferInstanceAs (AlgebraicGeometry.IsAffineHom (CategoryTheory.Limits.pullback.snd f (Y.fromSpecResidueField y)))⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X h x; have := h; exact (inferInstance : AlgebraicGeometry.Scheme.IsGermInjective X) x⟩

end GapDeviceVA10.Proofs
