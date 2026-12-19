import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension by zero of a stalk complex.
Regenerate the pin with

    lake exe leanify prepare tests/GapStalkExtensionComparison/article.tex --lean tests/GapStalkExtensionComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStalkExtensionComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStalkExtensionComparison "article.tex" "fnv1a64:0de14affd18ec9e2" with GapStalkExtensionComparison.vocabulary
