import GapBaseJC5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapBaseJC5.Proofs
open GapBaseJC5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X c x A h; subst h; induction c using Quotient.inductionOn' with | h l => exact (@List.mem_toFinset _ (Classical.decEq X) l x).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X c; exact congrArg Nat.cast (Cycle.card_toMultiset c)⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; trivial, by
  unfold claim2; intro X _ f h; rw [dite_eq_left h]; exact @Equiv.Perm.nodup_toCycle X (Fintype.ofFinite X) (Classical.decEq X) _ _⟩

end GapBaseJC5.Proofs
