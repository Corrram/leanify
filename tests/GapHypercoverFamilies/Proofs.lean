import GapHypercoverFamilies.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHypercoverFamilies.Proofs
open GapHypercoverFamilies Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i f i
  exact f.w₀ i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact ⟨A.2.2.1, rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i A hg X R hR
  obtain ⟨E,hE,h⟩ := @GrothendieckTopology.OneHypercoverFamily.IsGenerating.le _ _ A.1 A.2 hg X R hR
  exact ⟨E,hE,h⟩⟩

end GapHypercoverFamilies.Proofs
