import GapFullObjects.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFullObjects.Proofs
open GapFullObjects Leanify.Types CategoryTheory

section
variable {C : Type} [Leanify.Types.SmallCategory C]

theorem fullIso {D : Set C} (A B : JFFullObjOf C) (ha : JFFullObjOnOf D A) (hb : JFFullObjOnOf D B)
    (h : Nonempty (JFFullObjUnderlyingOf A ≅ JFFullObjUnderlyingOf B)) : JFFullObjIsoOf B A := by
  obtain ⟨D', A⟩ := A
  obtain ⟨D'', B⟩ := B
  change D' = D at ha
  change D'' = D at hb
  subst D'
  subst D''
  exact ⟨rfl, ⟨ObjectProperty.isoMk _ h.some⟩⟩


end


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ D A ha B hb X Y h1 h2 hi
  subst X Y
  exact fullIso A B ha hb hi⟩

end GapFullObjects.Proofs
