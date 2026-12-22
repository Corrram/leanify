import GapUnblockJB792.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB792.Proofs
open GapUnblockJB792 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact smoothSheafCommRing.eval_germ z.U z.x z.h z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact smoothSheaf.eval_germ z.U z.x z.h z.f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact CategoryTheory.congr_fun (smoothSheafCommRing.forgetStalk_hom_comp_evalHom _ _ _ _ z.x) _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact smoothSheafCommRing.eval_surjective _ _ _ _ z.x⟩

end GapUnblockJB792.Proofs
