import GapCatJD6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD6.Proofs
open GapCatJD6 Leanify.Types CategoryTheory

/- rightconefull -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _ _
  exact (inferInstanceAs ((WithTerminal.incl (C := C)).Full))⟩
/- rightconefaithful -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ _ _
  exact (inferInstanceAs ((WithTerminal.incl (C := C)).Faithful))⟩
/- rightconepoint -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ _ _
  exact ⟨WithTerminal.starTerminal⟩⟩
/- rightconemap -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ D _ F h
  refine ⟨fun {X Y} f g e => ?_⟩
  cases X <;> cases Y
  · exact h.map_injective e
  · exact Subsingleton.elim (α := PUnit) f g
  · exact PEmpty.elim f
  · exact Subsingleton.elim (α := PUnit) f g⟩

end GapCatJD6.Proofs
