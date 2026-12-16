import GapCatJD10.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD10.Proofs
open GapCatJD10 Leanify.Types CategoryTheory

/- addmonforget1 -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _
  exact (inferInstanceAs ((AddMon.forget C).Faithful))⟩
/- addmonforget2 -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ _ _
  exact (inferInstanceAs ((AddGrp.forget C).Faithful))⟩
/- addmonforget3 -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ _ _ _
  exact (inferInstanceAs ((AddGrp.forget₂Mon C).Full))⟩
/- addmonunder -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ X Y A ⟨h, ⟨e⟩⟩
  subst h
  exact ⟨(AddGrp.fullyFaithfulForget₂Mon C).preimageIso e⟩⟩
/- trivialaddmoninit -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ _
  exact ⟨Limits.IsInitial.ofUnique (AddMon.trivial C)⟩⟩

end GapCatJD10.Proofs
