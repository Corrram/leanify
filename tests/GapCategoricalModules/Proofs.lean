import GapCategoricalModules.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCategoricalModules.Proofs
open GapCategoricalModules Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i f h
  let _ := f.1.act
  exact f.2.2.2.isModHom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i f
  exact IsMonHom.one_hom f.2.2.hom⟩

end GapCategoricalModules.Proofs
