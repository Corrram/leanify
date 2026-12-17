import GapSiteDiagrams.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSiteDiagrams.Proofs
open GapSiteDiagrams Leanify.Types CategoryTheory

theorem presieveMember {C : Type} [Leanify.Types.SmallCategory C] {R : JFPresieveOf C}
    (P : JFHyperPresieveOf C) (h : JFHyperPresieveForOf R P) :
    JFPresieveMemOf R (JFHyperPresieveArrowOf P) := by
  change P.1 = R at h
  subst R
  exact ⟨rfl,P.2.property⟩

theorem squareMono {C : Type} [Leanify.Types.SmallCategory C] (P : JFHyperSquareOf C) :
    Mono (JFHyperSquareLeftOf P) := P.2.mono_f₁₃

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  exact presieveMember _ h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply squareMono⟩

end GapSiteDiagrams.Proofs
