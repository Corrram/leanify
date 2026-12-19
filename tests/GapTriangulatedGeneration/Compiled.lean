import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generating triangulated categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapTriangulatedGeneration/article.tex --lean tests/GapTriangulatedGeneration/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTriangulatedGeneration.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTriangulatedGeneration "article.tex" "fnv1a64:da6ae5779c9d0111" with GapTriangulatedGeneration.vocabulary
