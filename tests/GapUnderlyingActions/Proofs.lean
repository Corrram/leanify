import GapUnderlyingActions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnderlyingActions.Proofs
open GapUnderlyingActions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c m f g h
  exact Bimod.Hom.ext h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R r t h f
  exact map_zero f.2.2.hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R r f
  exact (CommHopfAlgCat.ofIso f.2.2).bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c f
  exact Quiver.FreeGroupoid.redStep.step f.1 f.2.1 f.2.2⟩

end GapUnderlyingActions.Proofs
