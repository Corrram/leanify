import GapModuleMonoidConversions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapModuleMonoidConversions.Proofs
open GapModuleMonoidConversions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R h A
  exact (ModuleCat.monModuleEquivalenceAlgebra (R := R)).unitIso.hom_inv_id_app A⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R h A
  exact (ModuleCat.monModuleEquivalenceAlgebraForget (R := R)).hom_inv_id_app A⟩

end GapModuleMonoidConversions.Proofs
