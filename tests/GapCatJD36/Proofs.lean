import GapCatJD36.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD36.Proofs
open GapCatJD36 Leanify.Types CategoryTheory

/- skincl -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _ _
  exact (inferInstanceAs ((fromSkeleton C).IsEquivalence))⟩
/- skcanon -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ _ _
  exact (inferInstanceAs ((skeletonEquivalence C).inverse.IsEquivalence))⟩
/- skisskeletal -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ _ _
  exact ⟨fun _ _ h => skeleton_skeletal C h⟩⟩
/- skclass -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ X Y _
  exact toSkeleton_eq_toSkeleton_iff.symm⟩
/- skunder -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ X _ P h
  change P = toSkeleton X at h
  subst h
  exact ⟨fromSkeletonToSkeletonIso X⟩⟩
/- skmapfaithful -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ D _ F h
  exact (inferInstanceAs F.mapSkeleton.Faithful)⟩
/- skmapfull -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _ D _ F h
  exact (inferInstanceAs F.mapSkeleton.Full)⟩
/- skofequiv -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro C _ K _ J h
  exact h.eqv⟩
/- skofskeletal -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro C _ K _ J h
  exact ⟨h.skel⟩⟩
/- skofinj -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro C _ K _ J h hK
  exact ⟨hK.out, h⟩⟩

end GapCatJD36.Proofs
