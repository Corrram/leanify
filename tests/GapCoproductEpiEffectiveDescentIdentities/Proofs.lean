import GapCoproductEpiEffectiveDescentIdentities.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoproductEpiEffectiveDescentIdentities.Proofs
open GapCoproductEpiEffectiveDescentIdentities Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let : ∀ {Z : C} (g : Z ⟶ Limits.colimit (Discrete.functor S.X)) (i : S.I), Limits.HasPullback g (Limits.Sigma.ι S.X i) := S.c
  let : ∀ {Z : C} (g : Z ⟶ Limits.colimit (Discrete.functor S.X)), Limits.HasCoproduct (fun i ↦ Limits.pullback g (Limits.Sigma.ι S.X i)) := S.u
  let : ∀ {Z : C} (g : Z ⟶ Limits.colimit (Discrete.functor S.X)), Epi (Limits.Sigma.desc (fun i ↦ Limits.pullback.fst g (Limits.Sigma.ι S.X i))) := S.v
  exact ((effectiveEpiFamilyStructOfEffectiveEpiDesc S.X S.f).uniq S.f (fun _ _ _ _ h => h) (𝟙 _) (fun _ => Category.comp_id _)).symm⟩

end GapCoproductEpiEffectiveDescentIdentities.Proofs
