import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the interchange isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapInterchangeLegs/article.tex --lean tests/GapInterchangeLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInterchangeLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInterchangeLegs "article.tex" "fnv1a64:acf268807c54e3a6" with GapInterchangeLegs.vocabulary
