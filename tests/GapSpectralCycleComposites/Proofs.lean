import GapSpectralCycleComposites.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpectralCycleComposites.Proofs
open GapSpectralCycleComposites Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  exact S.X.cyclesMap_comp S.a S.b S.f S.g S.p S.q S.u S.v (S.u ≫ S.v) S.n rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h S
  exact S.X.opcyclesMap_comp S.a S.b S.f S.g S.p S.q S.u S.v (S.u ≫ S.v) S.n rfl⟩

end GapSpectralCycleComposites.Proofs
