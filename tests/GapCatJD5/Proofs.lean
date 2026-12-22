import GapCatJD5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD5.Proofs
open GapCatJD5 Leanify.Types CategoryTheory

/- leftconefull -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _ _
  exact (inferInstanceAs ((WithInitial.incl (C := C)).Full))⟩
/- leftconefaithful -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ _ _
  exact (inferInstanceAs ((WithInitial.incl (C := C)).Faithful))⟩
/- leftconepoint -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ _ _
  exact ⟨WithInitial.starInitial⟩⟩
/- leftconemap -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ D _ F h
  refine ⟨fun {X Y} f g e => ?_⟩
  cases X <;> cases Y
  · exact h.map_injective e
  · exact PEmpty.elim f
  · exact Subsingleton.elim (α := PUnit) f g
  · exact Subsingleton.elim (α := PUnit) f g⟩
/- comonadprod -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ _ X Y G T ⟨h1, h2⟩
  subst h1 h2
  exact ⟨Iso.refl _⟩⟩

end GapCatJD5.Proofs
