import GapCatJD21.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD21.Proofs
open GapCatJD21 Leanify.Types CategoryTheory

/- disciso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I X Y f
  exact (inferInstanceAs (IsIso (C := Discrete I) f))⟩
/- disceq -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro I X Y f
  exact Discrete.ext (Discrete.eq_of_hom f)⟩
/- discequiv -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro I J e h
  exact (inferInstanceAs (Discrete.equivalence (Equiv.ofBijective e h)).functor.IsEquivalence)⟩
/- discsurj -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro I J e h j
  obtain ⟨i, ⟨f⟩⟩ := h.mem_essImage (⟨j⟩ : Discrete J)
  exact ⟨i.as, Discrete.eq_of_hom f.hom⟩⟩
/- discfull -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro I J e h
  refine ⟨fun {X Y} f => ⟨eqToHom (Discrete.ext (h (Discrete.eq_of_hom f))), ?_⟩⟩
  exact Subsingleton.elim (α := ((⟨e X.as⟩ : Discrete J) ⟶ ⟨e Y.as⟩)) _ _⟩
/- discfamsurj -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ I X h
  refine ⟨fun Y => ?_⟩
  obtain ⟨i, hi⟩ := h Y
  exact ⟨⟨i⟩, ⟨eqToIso hi⟩⟩⟩
/- discfamfaithful -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _ I X
  exact ⟨fun {A B} f g _ => Subsingleton.elim (α := (A ⟶ B)) f g⟩⟩

end GapCatJD21.Proofs
