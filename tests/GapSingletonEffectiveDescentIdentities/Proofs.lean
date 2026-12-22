import GapSingletonEffectiveDescentIdentities.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSingletonEffectiveDescentIdentities.Proofs
open GapSingletonEffectiveDescentIdentities Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  exact ((effectiveEpiFamilyStructSingletonOfEffectiveEpi S.f).uniq (fun (_ : Unit) => S.f) (fun _ _ _ _ h => h) (𝟙 _) (fun _ => Category.comp_id _)).symm⟩

end GapSingletonEffectiveDescentIdentities.Proofs
