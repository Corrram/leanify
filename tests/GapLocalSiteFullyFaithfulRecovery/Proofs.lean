import GapLocalSiteFullyFaithfulRecovery.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalSiteFullyFaithfulRecovery.Proofs
open GapLocalSiteFullyFaithfulRecovery Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.h
  let := S.l
  let := S.s
  let := S.p
  exact ⟨(GrothendieckTopology.IsLocalSite.fullyFaithfulConstantSheaf.{0} S.J S.D).preimage_map S.f, (GrothendieckTopology.IsLocalSite.fullyFaithfulCoconstantSheaf.{0} S.J S.D).preimage_map S.f⟩⟩

end GapLocalSiteFullyFaithfulRecovery.Proofs
