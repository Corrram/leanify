import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a product transformation on a common source.
Regenerate the pin with

    lake exe leanify prepare tests/GapParallelProductComponents/article.tex --lean tests/GapParallelProductComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapParallelProductComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapParallelProductComponents "article.tex" "fnv1a64:c3a3a897bf0568c3" with GapParallelProductComponents.vocabulary
