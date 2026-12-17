import GapUnblockJB199.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB199.Proofs
open GapUnblockJB199 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact p.2.isLt⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X a
  exact Nat.cast_nonneg a.size⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  cases p <;> rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  classical
  rcases p with ⟨A,S,M,x,y,w,q⟩
  cases q <;> simp [NFA.Path.supp]⟩

end GapUnblockJB199.Proofs
