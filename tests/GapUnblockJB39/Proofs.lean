import GapUnblockJB39.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB39.Proofs
open GapUnblockJB39 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X; exact inferInstanceAs (SequentialSpace (lightCondSetToTopCat.obj (show LightCondSet.{0} from X)))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ M; exact LightCondMod.isDiscrete_iff_isDiscrete_forget R M⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro A; exact LightCondMod.isDiscrete_iff_isDiscrete_forget ℤ A⟩

end GapUnblockJB39.Proofs
