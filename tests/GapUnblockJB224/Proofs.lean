import GapUnblockJB224.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB224.Proofs
open GapUnblockJB224 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let := p.q
  exact MvQPF.abs_repr (MvQPF.Comp.get p.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro A c
  exact MvQPF.abs_repr (F := MvQPF.Const c.1 A) (α := c.2.1) c.2.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro c
  exact Quot.exists_rep c.x⟩

end GapUnblockJB224.Proofs
