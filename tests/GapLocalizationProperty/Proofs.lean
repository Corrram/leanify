import GapLocalizationProperty.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizationProperty.Proofs
open GapLocalizationProperty Leanify.Types CategoryTheory

theorem factors {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    {W : Set (ArrowsOf C)} {E : JFCatSmallOf} {L : UFunctorOf C D}
    (h : JFLocStrictOf W E L) : JFLocFactorsOf W E L := by
  obtain ⟨u⟩ := h
  intro F
  refine ⟨u.lift F.obj F.property, u.fac F.obj F.property, ?_⟩
  intro G e
  exact u.uniq _ _ (e.trans (u.fac F.obj F.property).symm)
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h F
  exact factors h F⟩

end GapLocalizationProperty.Proofs
