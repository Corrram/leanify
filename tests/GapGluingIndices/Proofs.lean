import GapGluingIndices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGluingIndices.Proofs
open GapGluingIndices Leanify.Types CategoryTheory

theorem glueIso {C : Type} [Leanify.Types.SmallCategory C] (i : JFHyperGlueOf C) :
    IsIso (JFHyperGlueDiagOf i) := i.1.f_id i.2

theorem glueMono {C : Type} [Leanify.Types.SmallCategory C] (i : JFHyperOffGlueOf C) :
    Mono (JFHyperOffGlueDiagOf i) := by
  unfold JFHyperOffGlueDiagOf
  infer_instance

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply glueIso⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply glueMono⟩

end GapGluingIndices.Proofs
