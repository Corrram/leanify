import GapDualJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapDualJC2.Proofs
open GapDualJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro X Y z s h t a b; exact h, by
  unfold claim0; intro X Y f s hs B a ha D hD; obtain ⟨F, rfl⟩ := hs; have e : D = PFun.core f B := Set.ext hD; subst e; rw [ha, ZFilOf_sets]; exact Iff.rfl⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro X Y z s h t _ a b; exact h, by
  unfold claim1; intro X Y R s hs B hB a ha A hA; obtain ⟨F, rfl⟩ := hs; have e : A = (JCRel R).preimage B := Set.ext hA; subst e; rw [ha, ZFilOf_sets]; exact (Filter.mem_rcomap' _ _ _).2 ⟨B, hB, subset_rfl⟩⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro X Y _ _ _ _ z s h t; exact h, by
  unfold claim2; intro X Y _ _ _ _ f s hs y hy V hV A hA hyV; rw [dite_eq_left hs] at hy; have h1 := (ultrafilter_extend_eq_iff (f := f) (b := hs.choose) (c := y)).1 hy.symm; have e : A = f ⁻¹' V := Set.ext hA; subst e; have h2 : V ∈ (hs.choose.map f : Filter Y) := h1 (hV.mem_nhds hyV); have h3 : f ⁻¹' V ∈ (hs.choose : Filter X).sets := h2; rwa [hs.choose_spec] at h3⟩

end GapDualJC2.Proofs
