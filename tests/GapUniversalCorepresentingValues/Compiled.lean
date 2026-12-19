import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal element under corepresentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalCorepresentingValues/article.tex --lean tests/GapUniversalCorepresentingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalCorepresentingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalCorepresentingValues "article.tex" "fnv1a64:fdaa7f0adea8fca8" with GapUniversalCorepresentingValues.vocabulary
