import GapCatJD37.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD37.Proofs
open GapCatJD37 Leanify.Types CategoryTheory

/- injobj -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ P
  exact (ObjectProperty.FullSubcategory.property P : Injective _)⟩
/- injfull -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _
  exact (inferInstanceAs ((InjectiveObject.ι C).Full))⟩
/- injfaithful -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _
  exact (inferInstanceAs ((InjectiveObject.ι C).Faithful))⟩
/- subtermthin -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ P Q f g
  exact Subsingleton.elim (α := ((P : Subterminals C) ⟶ Q)) f g⟩
/- subtermobj -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ P
  exact ObjectProperty.FullSubcategory.property P⟩
/- subtermfull -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _
  exact (inferInstanceAs ((subterminalInclusion C).Full))⟩
/- subtermfaithful -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _
  exact (inferInstanceAs ((subterminalInclusion C).Faithful))⟩
/- centrecomm -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro C _ F α β h
  subst h
  ext X
  simpa using (α.naturality (β.app X))⟩

end GapCatJD37.Proofs
