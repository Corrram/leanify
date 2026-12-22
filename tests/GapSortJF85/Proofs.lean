import GapSortJF85.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF85.Proofs
open GapSortJF85 Leanify.Types CategoryTheory AlgebraicGeometry

/- constantcovering -/
unseal Leanify.Types.JFSetCatOf in
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro J hJ A B f S hS T hT h; subst hJ; subst h; exact CategoryTheory.discreteSieve_mem _⟩
/- coveringcontains -/
unseal Leanify.Types.JFSetCatOf in
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro J hJ A B f S hS T hT h; subst hJ; obtain ⟨_, S⟩ := S; replace hS := hS.symm; subst hS; obtain ⟨h1, rfl, _, x, hx⟩ := h; refine ⟨rfl, ?_⟩; have h := S.downward_closed (h1 x) (TypeCat.ofHom fun _ : (B : Type) => PUnit.unit)
  have e : f = (TypeCat.ofHom (fun _ : (B : Type) => PUnit.unit) ≫ TypeCat.ofHom fun _ => x) := CategoryTheory.ConcreteCategory.hom_ext (C := Type) _ _ hx
  rw [e]; exact h⟩
/- onepointcovering -/
unseal Leanify.Types.JFSetCatOf in
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro J hJ A B f R hR h; subst hJ; subst h; exact CategoryTheory.generate_discretePresieve_mem _⟩
/- trivialpoint -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ X J h; exact h.symm⟩

end GapSortJF85.Proofs
