import GapBaseJC4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapBaseJC4.Proofs
open GapBaseJC4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X w h; classical exact FreeGroup.reduceCyclically.isCyclicallyReduced h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X w g h e; classical obtain ⟨rfl, rfl⟩ := e; rw [FreeGroup.mul_mk, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X x y g h; obtain ⟨h1, h2⟩ := h; exact congrArg Prod.fst (Option.some.inj (Eq.trans (Eq.symm h1) h2))⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro X c hc x hx y; refine ⟨⟨hc, hx⟩, fun h => ⟨hc, ?_⟩⟩; rw [dite_eq_left ⟨hc, hx⟩] at h; subst h; exact @Cycle.prev_mem X (Classical.decEq X) _ _ _ _, by
  unfold claim3; intro X c hc x hx y h; rw [dite_eq_left ⟨hc, hx⟩] at h; subst h; rw [dite_eq_left ⟨hc, @Cycle.prev_mem X (Classical.decEq X) _ _ _ _⟩]; exact @Cycle.next_prev X (Classical.decEq X) _ _ _ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X Y f c; induction c using Quotient.inductionOn' with | h l => exact congrArg Nat.cast (List.length_map f)⟩

end GapBaseJC4.Proofs
