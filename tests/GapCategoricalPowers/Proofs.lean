import GapCategoricalPowers.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCategoricalPowers.Proofs
open GapCategoricalPowers Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h A
  obtain ⟨I,X,Y,g⟩ := A
  apply Quiver.Hom.op_inj
  apply ((Limits.piConstAdj X).homEquiv I (Opposite.op Y)).injective
  rw [Quiver.Hom.op_unop, Equiv.apply_symm_apply]
  ext i
  change g i = Limits.Pi.lift g ≫ Limits.Pi.π _ i
  simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h A
  obtain ⟨I,X,Y,g⟩ := A
  apply ((Limits.sigmaConstAdj X).homEquiv I Y).injective
  rw [Equiv.apply_symm_apply]
  ext i
  change g i = Limits.Sigma.ι _ i ≫ Limits.Sigma.desc g
  simp⟩

end GapCategoricalPowers.Proofs
