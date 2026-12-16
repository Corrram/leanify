import GapMatroidJC5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapMatroidJC5.Proofs
open GapMatroidJC5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X; have e : (Set.ofPred fun _ : X => ¬True) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x h => (show ¬True from h) trivial
  exact (congrArg Matroid.freeOn e).trans (Matroid.freeOn_empty X)⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; apply_assumption; assumption, by
  unfold claim1; intro X A B h I N hN e; subst e; exact (Matroid.uniqueBaseOn_isBase_iff h).trans Set.ext_iff⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro X Y M hM N hN f hf A hA B hB; exact hf.injective.injOn, by
  unfold claim2; intro X Y M hM N hN f hf A hA B hB e; have h : Set.InjOn f M.E := hf.injective.injOn; rw [dite_eq_left h] at e; subst e; exact Matroid.map_indep_iff.2 ⟨A, hA, Set.ext hB⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X Y N hN f hf A B hB M hM h; obtain ⟨rfl, h⟩ := h; have e : B = f '' A := Set.ext hB; subst e; exact Matroid.comap_indep_iff.2 ⟨h, hf.injOn⟩⟩

end GapMatroidJC5.Proofs
