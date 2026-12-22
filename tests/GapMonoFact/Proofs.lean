import GapMonoFact.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMonoFact.Proofs
open GapMonoFact Leanify.Types CategoryTheory

section
variable {C : Type} [Leanify.Types.SmallCategory C]

theorem monoFirst {X Y : C} (f : X ⟶ Y) (P : JFCatMonoFactOf C) (h : JFCatMonoAtOf f P)
    (hf : Mono f) : Mono (JFCatMonoEOf P) := by
  obtain ⟨X', Y', f', P⟩ := P
  change (⟨X, Y, f⟩ : ArrowsOf C) = ⟨X', Y', f'⟩ at h
  cases h
  exact mono_of_mono_fac P.fac

theorem monoSecond (P : JFCatMonoFactOf C) : Mono (JFCatMonoMOf P) :=
  P.2.2.2.m_mono


end


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply monoSecond⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ X Y f P hp hf
  exact monoFirst f P hp hf⟩

end GapMonoFact.Proofs
