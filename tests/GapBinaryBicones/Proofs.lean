import GapBinaryBicones.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBinaryBicones.Proofs
open GapBinaryBicones Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  exact ⟨A.2.2.inl_snd, A.2.2.inr_fst⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC z A
  exact mono_of_mono_fac A.2.2.inl_fst⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC z A
  exact epi_of_epi_fac A.2.2.inr_snd⟩

end GapBinaryBicones.Proofs
