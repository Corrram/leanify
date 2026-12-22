import GapUnblockJB2141.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2141.Proofs
open GapUnblockJB2141 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact fun _ h => congrArg Metric.PiNatEmbed.ofPiNat (Metric.PiNatEmbed.embed_injective z.h h)⟩

end GapUnblockJB2141.Proofs
