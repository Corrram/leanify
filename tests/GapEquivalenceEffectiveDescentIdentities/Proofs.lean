import GapEquivalenceEffectiveDescentIdentities.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEquivalenceEffectiveDescentIdentities.Proofs
open GapEquivalenceEffectiveDescentIdentities Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.a
  exact ((effectiveEpiFamilyStructOfEquivalence S.e S.X S.f).uniq (fun i => S.e.functor.map (S.f i)) (fun _ _ _ _ h => h) (𝟙 _) (fun _ => Category.comp_id _)).symm⟩

end GapEquivalenceEffectiveDescentIdentities.Proofs
