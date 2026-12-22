import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Closure under operations and finite generation.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructureClosures/article.tex --lean tests/GapStructureClosures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructureClosures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructureClosures "article.tex" "fnv1a64:cf26597681154e31" with GapStructureClosures.vocabulary
