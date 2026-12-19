import GapUnblockJB521.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB521.Proofs
open GapUnblockJB521 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p x _ ε hε
  obtain ⟨s,hs,hle⟩ := p.v.nontrivial x ε hε
  exact ⟨s,⟨hs,hs⟩,hle⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p
  exact p.v.fineSubfamilyOn_iff_frequently⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ p x
  exact p.v.filterAt_neBot x⟩

end GapUnblockJB521.Proofs
