import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Enriched homs as limits.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedHomLimits/article.tex --lean tests/GapEnrichedHomLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedHomLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedHomLimits "article.tex" "fnv1a64:41ec1cfe9f675384" with GapEnrichedHomLimits.vocabulary
