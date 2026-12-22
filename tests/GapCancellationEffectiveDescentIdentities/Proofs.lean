import GapCancellationEffectiveDescentIdentities.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCancellationEffectiveDescentIdentities.Proofs
open GapCancellationEffectiveDescentIdentities Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  exact ((effectiveEpiFamilyStructOfComp S.g S.f).uniq S.f (fun _ _ _ _ h => h) (𝟙 _) (fun _ => Category.comp_id _)).symm⟩

end GapCancellationEffectiveDescentIdentities.Proofs
