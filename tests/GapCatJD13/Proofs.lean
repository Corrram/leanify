import GapCatJD13.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD13.Proofs
open GapCatJD13 Leanify.Types CategoryTheory

/- commforget1 -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _ _ _
  exact (inferInstanceAs ((CommMon.forget C).Faithful))⟩
/- commforget2 -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ _ _ _
  exact (inferInstanceAs ((CommGrp.forget C).Faithful))⟩
/- commfull1 -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ _ _ _ _
  exact (inferInstanceAs ((CommMon.forget₂Mon C).Full))⟩
/- commfull2 -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ _ _ _ _
  exact (inferInstanceAs ((CommGrp.forget₂Grp C).Full))⟩
/- commfull3 -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ _ _ _ _ _ _
  exact (inferInstanceAs ((CommGrp.forget₂CommMon C).Full))⟩
/- communder1 -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ _ _ X Y A ⟨h, ⟨e⟩⟩
  subst h
  exact ⟨(CommMon.fullyFaithfulForget₂Mon C).preimageIso e⟩⟩
/- communder2 -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _ _ _ X Y A ⟨h, ⟨e⟩⟩
  subst h
  exact ⟨(CommGrp.fullyFaithfulForget₂Grp C).preimageIso e⟩⟩
/- communder3 -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro C _ _ _ X Y A _ ⟨h, ⟨e⟩⟩
  subst h
  exact ⟨(CommGrp.fullyFaithfulForget₂CommMon C).preimageIso e⟩⟩

end GapCatJD13.Proofs
