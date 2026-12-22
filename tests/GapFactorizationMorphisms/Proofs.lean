import GapFactorizationMorphisms.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFactorizationMorphisms.Proofs
open GapFactorizationMorphisms Leanify.Types CategoryTheory

theorem firstMono {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} {f : X ⟶ Y} (P : JFPDnFactorOf C)
    (e : JFPDnFactorForOf f P) (h : Mono f) : JFPDnFirstMonoOf P := by
  have : Mono P.2.2.1 := Eq.mp (congrArg (fun a : ArrowsOf C => Mono a.2.2) e) h
  exact mono_of_mono_fac P.2.2.2.ι_π
theorem bothFactors {C : Type} [Leanify.Types.SmallCategory C] (P : JFPDnFactorHomOf C) :
    JFPDnFactorCommOf P := ⟨P.2.2.2.2.2.ι_h,P.2.2.2.2.2.h_π⟩
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i e h
  exact firstMono _ e h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply bothFactors⟩

end GapFactorizationMorphisms.Proofs
