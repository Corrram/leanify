import GapUnblockJB191.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB191.Proofs
open GapUnblockJB191 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  exact p.hmul_e_e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X p
  let := p
  exact fun _ h => h.isBounded⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X p
  let := p
  obtain ⟨x,h,_⟩ := p.lt_norm_lt 1 2 zero_le_one one_lt_two
  exact ⟨x,h⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  exact fun x y h => p.sqrt_mul_sqrt (x,y) h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ p
  exact fun _ => isOpen_lt p.continuous_enorm continuous_const⟩

end GapUnblockJB191.Proofs
