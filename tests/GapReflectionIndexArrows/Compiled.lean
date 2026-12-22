import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generating arrows of a reflection.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflectionIndexArrows/article.tex --lean tests/GapReflectionIndexArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflectionIndexArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflectionIndexArrows "article.tex" "fnv1a64:ab3c703ece1e82c6" with GapReflectionIndexArrows.vocabulary
