import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bicone reindexing.
Regenerate the pin with

    lake exe leanify prepare tests/GapWhiskeredBicones/article.tex --lean tests/GapWhiskeredBicones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWhiskeredBicones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWhiskeredBicones "article.tex" "fnv1a64:f13bff4a8d56c1ec" with GapWhiskeredBicones.vocabulary
