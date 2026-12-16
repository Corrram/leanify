import GapCatJD9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD9.Proofs
open GapCatJD9 Leanify.Types CategoryTheory

/- monforget1 -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _
  exact (inferInstanceAs ((Mon.forget C).Faithful))⟩
/- monforget2 -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ _ _
  exact (inferInstanceAs ((Grp.forget C).Faithful))⟩
/- monforget3 -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ _ _ _
  exact (inferInstanceAs ((Grp.forget₂Mon C).Full))⟩
/- monunder -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ X Y A ⟨h, ⟨e⟩⟩
  subst h
  exact ⟨(Grp.fullyFaithfulForget₂Mon C).preimageIso e⟩⟩
/- trivialmoninit -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ _
  exact ⟨Limits.IsInitial.ofUnique (Mon.trivial C)⟩⟩

end GapCatJD9.Proofs
