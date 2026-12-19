import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a compatible extension to the least stage.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialRestrictionValue/article.tex --lean tests/GapInitialRestrictionValue/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialRestrictionValue.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialRestrictionValue "article.tex" "fnv1a64:568ea768cd997004" with GapInitialRestrictionValue.vocabulary
