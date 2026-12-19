import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent of the epimorphic refinement family along itself.
Regenerate the pin with

    lake exe leanify prepare tests/GapCancellationEffectiveDescentIdentities/article.tex --lean tests/GapCancellationEffectiveDescentIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCancellationEffectiveDescentIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCancellationEffectiveDescentIdentities "article.tex" "fnv1a64:1e74658c4a6a9fda" with GapCancellationEffectiveDescentIdentities.vocabulary
