import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The induced map of Day internal homs on projections.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayInternalMappingComponents/article.tex --lean tests/GapDayInternalMappingComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayInternalMappingComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayInternalMappingComponents "article.tex" "fnv1a64:0fa86773126b2ff7" with GapDayInternalMappingComponents.vocabulary
