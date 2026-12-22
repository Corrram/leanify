import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Discrete tilings.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteTilesData/article.tex --lean tests/GapDiscreteTilesData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteTilesData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteTilesData "article.tex" "fnv1a64:217b30401721e81d" with GapDiscreteTilesData.vocabulary
