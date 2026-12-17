import GapGrothendieck.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGrothendieck.Proofs
open GapGrothendieck Leanify.Types CategoryTheory

section
variable {C : Type} [Leanify.Types.SmallCategory C]

theorem grBase {F G : UFunctorOf C JFCatSmallOf} (α : F ⟶ G) (V : JFGrobjOf C) (hV : JFGrOfFunctorOf F V) :
    JFGrobaseOf (JFGroMapOf V α) = JFGrobaseOf V := by
  obtain ⟨F', V⟩ := V
  change F' = F at hV
  subst F
  unfold JFGroMapOf
  rw [dite_eq_left rfl]
  rfl


end


theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; assumption, by
  unfold claim0
  intro C _ F G α V hV W hW h
  subst W
  exact grBase α V hV⟩

end GapGrothendieck.Proofs
