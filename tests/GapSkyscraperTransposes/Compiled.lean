import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The skyscraper correspondence.
Regenerate the pin with

    lake exe leanify prepare tests/GapSkyscraperTransposes/article.tex --lean tests/GapSkyscraperTransposes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSkyscraperTransposes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSkyscraperTransposes "article.tex" "fnv1a64:e1cdc4a4f365c1f0" with GapSkyscraperTransposes.vocabulary
