import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The associator of enriched functors on underlying categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedAssociatorValues/article.tex --lean tests/GapEnrichedAssociatorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedAssociatorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedAssociatorValues "article.tex" "fnv1a64:583db7389be2305d" with GapEnrichedAssociatorValues.vocabulary
