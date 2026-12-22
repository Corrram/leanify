import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections and embeddings over an optional point.
Regenerate the pin with

    lake exe leanify prepare tests/GapOptionalFibers/article.tex --lean tests/GapOptionalFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOptionalFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOptionalFibers "article.tex" "fnv1a64:6e3c019a20b22af6" with GapOptionalFibers.vocabulary
