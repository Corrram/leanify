import GapLeibnizDiagrams.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLeibnizDiagrams.Proofs
open GapLeibnizDiagrams Leanify.Types CategoryTheory

theorem pushoutEpi {C : Type} [Leanify.Types.SmallCategory C] (P : JFEnPushoutOf C)
    (h : JFEnPushoutLegOf P) : Epi (JFEnPushoutComparisonOf P) := by
  let _ : Epi (P.2.2.2.2.2.2.2.2.2.inl ≫ P.2.2.2.2.2.2.2.2.2.ι) := h
  exact epi_of_epi P.2.2.2.2.2.2.2.2.2.inl P.2.2.2.2.2.2.2.2.2.ι

theorem pullbackMono {C : Type} [Leanify.Types.SmallCategory C] (P : JFEnPullbackOf C)
    (h : JFEnPullbackLegOf P) : Mono (JFEnPullbackComparisonOf P) := by
  let _ : Mono (P.2.2.2.2.2.2.2.2.2.π ≫ P.2.2.2.2.2.2.2.2.2.fst) := h
  exact mono_of_mono P.2.2.2.2.2.2.2.2.2.π P.2.2.2.2.2.2.2.2.2.fst

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  exact pushoutEpi _ h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  exact pullbackMono _ h⟩

end GapLeibnizDiagrams.Proofs
