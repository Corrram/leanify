import GapWordJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapWordJC2.Proofs
open GapWordJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X; exact Nat.cast_zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X w; simp⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X c h; refine (Cycle.Nodup.nontrivial_iff h.2).2 fun k => ?_; have h1 : 2 ≤ Cycle.length c := by exact_mod_cast h.1
  have h2 : Cycle.length c ≤ 1 := Cycle.length_subsingleton_iff.1 k
  omega⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X c t ht x hx y hy h; have := ht; exact Cycle.forall_eq_of_chain h hx hy⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro X c hc x hx f; exact ⟨fun _ => hc, fun _ => ⟨hc, hx⟩⟩, by
  unfold claim4; intro X c hc x hx f hf; rw [hf x, dite_eq_left hc, dite_eq_left ⟨hc, hx⟩]; classical convert Cycle.formPerm_apply_mem_eq_next c hc x hx⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X f x; exact Function.nodup_periodicOrbit⟩

end GapWordJC2.Proofs
