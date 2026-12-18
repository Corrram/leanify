import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Erased values and defined partial values.
Regenerate the pin with

    lake exe leanify prepare tests/GapDefinedValueData/article.tex --lean tests/GapDefinedValueData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDefinedValueData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDefinedValueData "article.tex" "fnv1a64:e2ef17c8f1fbafbf" with GapDefinedValueData.vocabulary
