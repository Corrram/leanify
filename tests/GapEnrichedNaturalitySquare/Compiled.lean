import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The naturality square of the underlying transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedNaturalitySquare/article.tex --lean tests/GapEnrichedNaturalitySquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedNaturalitySquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedNaturalitySquare "article.tex" "fnv1a64:23d4e6e9f1b2fccc" with GapEnrichedNaturalitySquare.vocabulary
