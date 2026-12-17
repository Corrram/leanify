import GapUnblockJB200.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB200.Proofs
open GapUnblockJB200 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X p
  simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X p
  exact Squash.ind (motive := fun q => JBSquashRepOf q) (fun x => ⟨x,rfl⟩) p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X p
  exact Quotient.exists_rep p.2.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro p
  exact TypeVec.prod_fst_mk p.2.1 p.2.2.2.2.1 p.2.2.2.2.2⟩

end GapUnblockJB200.Proofs
