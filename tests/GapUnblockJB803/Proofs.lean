import GapUnblockJB803.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB803.Proofs
open GapUnblockJB803 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.map z.H z.f⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ z
  exact Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.symm₂ z.H⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ z
  exact Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.hcomp z.H z.G⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ z
  exact Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.pathCast z.H z.h rfl⟩⟩

end GapUnblockJB803.Proofs
