import GapDiagonalFillers.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiagonalFillers.Proofs
open GapDiagonalFillers Leanify.Types CategoryTheory

theorem uniqueFiller {C : Type} [Leanify.Types.SmallCategory C] (K : JFDDFillerOf C)
    (h : Epi (JFDDFillerLeftOf K)) : JFDDFillerUniqueOf K := by
  obtain ⟨A,B,X,Y,f,i,p,g,sq,k⟩ := K
  change Epi i at h
  constructor
  intro u v
  have hl : u.l = v.l := (cancel_epi i).mp (u.fac_left.trans v.fac_left.symm)
  cases u
  cases v
  congr

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  exact uniqueFiller _ h⟩

end GapDiagonalFillers.Proofs
