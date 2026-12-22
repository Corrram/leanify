import GapCatJD39.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD39.Proofs
open GapCatJD39 Leanify.Types CategoryTheory

/- freydfull -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _
  exact (inferInstanceAs ((Preadditive.RightFreyd.functor C).Full))⟩
/- freydfaithful -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ _
  exact (inferInstanceAs ((Preadditive.RightFreyd.functor C).Faithful))⟩
/- freydquotfull -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _
  exact (inferInstanceAs ((Preadditive.RightFreyd.quotient C).Full))⟩
/- freydquotsurj -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _
  exact (inferInstanceAs ((Preadditive.RightFreyd.quotient C).EssSurj))⟩
/- ccfull -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ _ _
  exact (inferInstanceAs ((inducedFunctor (CommComon.toComon (C := C))).Full))⟩
/- ccfaithful -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ _ _
  exact (inferInstanceAs ((inducedFunctor (CommComon.toComon (C := C))).Faithful))⟩
/- cctriv -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _ _ _ P h
  exact congrArg CommComon.toComon h⟩
/- hopfobj -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro C _ _ _ P
  exact ⟨Hopf.hopf P⟩⟩
/- hopfiso -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro C _ _ _ P Q X Y ⟨hX, hY, ⟨e⟩⟩
  subst hX hY
  exact ⟨(inducedFunctor (Hopf.toBimon (C := C))).preimageIso e⟩⟩

end GapCatJD39.Proofs
