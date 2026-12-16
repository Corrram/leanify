import GapCatJD40.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD40.Proofs
open GapCatJD40 Leanify.Types CategoryTheory


theorem ringMonFaithful (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] [BraidedCategory C] : (RingObjCat.forget₂Mon C).Faithful where
  map_injective {X Y f g} h := by
    apply RingObjCat.hom_ext
    exact congrArg Mon.Hom.hom h
theorem ringAddMonFaithful (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] [BraidedCategory C] : (RingObjCat.forget₂AddMon C).Faithful where
  map_injective {X Y f g} h := by
    apply RingObjCat.hom_ext
    exact congrArg AddMon.Hom.hom h
/- ringforget -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _
  exact (inferInstanceAs ((RingObjCat.forget C).Faithful))⟩
/- ringmon -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ _
  exact ringMonFaithful C⟩
/- ringaddmon -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ _
  exact ringAddMonFaithful C⟩
/- commringforget -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ _
  exact (inferInstanceAs ((CommRingObjCat.forget C).Faithful))⟩
/- commringfull -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ _ _
  exact (inferInstanceAs ((CommRingObjCat.forget₂RingObjCat C).Full))⟩
/- commringfaithful -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ _ _
  exact (inferInstanceAs ((CommRingObjCat.forget₂RingObjCat C).Faithful))⟩

end GapCatJD40.Proofs
