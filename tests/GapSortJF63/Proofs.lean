import GapSortJF63.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF63.Proofs
open GapSortJF63 Leanify.Types CategoryTheory AlgebraicGeometry

/- modkernels -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ X Y K g; infer_instance⟩
/- modker -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ X Y K g h; subst h; exact ⟨ModuleCat.kernelIsoKer g⟩⟩
/- modkermono -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ X Y K g h; have h2 := (ModuleCat.mono_iff_ker_eq_bot g).1 h; have : Subsingleton (LinearMap.ker g.hom) := by rw [h2]; infer_instance
  exact ModuleCat.isZero_of_subsingleton _⟩
/- modimage -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ X Y K g h; subst h; exact ⟨ModuleCat.imageIsoRange g⟩⟩
/- modimageepi -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ X Y K g h; have : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).1 h; exact ⟨(LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 this)).toModuleIso⟩⟩
/- modcoker -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ X Y K g h; subst h; exact ⟨ModuleCat.cokernelIsoRangeQuotient g⟩⟩
/- modprod -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ X Y K g h; subst h; exact ⟨ModuleCat.biprodIsoProd X Y⟩⟩
/- abkermono -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X Y g h; exact CategoryTheory.Preadditive.mono_of_isZero_kernel g h⟩
/- abcokerepi -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X Y g h; have := h; exact CategoryTheory.Limits.isZero_cokernel_of_epi g⟩

end GapSortJF63.Proofs
