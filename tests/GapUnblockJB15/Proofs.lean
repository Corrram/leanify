import GapUnblockJB15.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB15.Proofs
open GapUnblockJB15 Leanify.Types

theorem comp_map {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {f : X → Z} (hf : Continuous f) {x y : X}
    (h : connectedComponent x = connectedComponent y) : connectedComponent (f x) = connectedComponent (f y) := by
  have h' : (ConnectedComponents.mk x) = ConnectedComponents.mk y := ConnectedComponents.coe_eq_coe.2 h
  have := congrArg hf.connectedComponentsMap h'
  exact ConnectedComponents.coe_eq_coe.1 (by simpa using this)
theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; exact fun X _ Z _ Y _ _ W _ _ t ht _ x y h => comp_map ht h, by
  unfold claim0; intro X _ Z _ Y _ i W _ j f hf g hg; subst hg
  refine j.equiv.symm.continuous.comp ?_
  have e : (fun c : Y => ConnectedComponents.mk (f (Function.surjInv ConnectedComponents.surjective_coe (i.equiv c)))) = hf.connectedComponentsMap ∘ i.equiv := by
    ext c; conv_rhs => rw [Function.comp_apply, ← Function.surjInv_eq ConnectedComponents.surjective_coe (i.equiv c)]
    rfl
  exact e ▸ hf.connectedComponentsMap_continuous.comp i.equiv.continuous⟩
theorem comp_lift {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [TotallyDisconnectedSpace Z] {f : X → Z} (hf : Continuous f) {x y : X}
    (h : connectedComponent x = connectedComponent y) : f x = f y :=
  hf.image_eq_of_connectedComponent_eq x y h
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; exact fun Z _ _ X _ Y _ _ s hs _ _ _ _ _ x y h => comp_lift hs h, by
  unfold claim1; intro Z _ _ X _ Y _ i f hf _ g x y hy hg; subst hy hg
  refine comp_lift hf (ConnectedComponents.coe_eq_coe.1 ?_)
  exact (Function.surjInv_eq ConnectedComponents.surjective_coe _).trans (Homeomorph.apply_symm_apply _ _)⟩

end GapUnblockJB15.Proofs
