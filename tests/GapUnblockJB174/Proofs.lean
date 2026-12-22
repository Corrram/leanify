import GapUnblockJB174.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB174.Proofs
open GapUnblockJB174 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  exact Quotient.exists_rep p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p
  exact Quotient.exists_rep p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ f
  obtain ⟨a,b,h,e⟩ := IsFractionRing.div_surjective f.1.CoordinateRing f.2
  exact ⟨a,b,nonZeroDivisors.ne_zero h,e.symm⟩⟩

end GapUnblockJB174.Proofs
