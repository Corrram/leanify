import GapInternalMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInternalMaps.Proofs
open GapInternalMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i f h
  let _ := f.1.act
  exact f.2.2.2.isAddModHom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i f
  exact IsAddMonHom.zero_hom f.2.2.hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i f
  exact IsComonHom.hom_counit f.2.2.hom⟩

end GapInternalMaps.Proofs
