import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recognizing valuation subrings.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationSubringConstructors/article.tex --lean tests/GapValuationSubringConstructors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationSubringConstructors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationSubringConstructors "article.tex" "fnv1a64:ef5531fd9e570777" with GapValuationSubringConstructors.vocabulary
