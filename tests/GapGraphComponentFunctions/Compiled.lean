import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functions on connected components.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphComponentFunctions/article.tex --lean tests/GapGraphComponentFunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphComponentFunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphComponentFunctions "article.tex" "fnv1a64:8ac4437ff10d53b9" with GapGraphComponentFunctions.vocabulary
