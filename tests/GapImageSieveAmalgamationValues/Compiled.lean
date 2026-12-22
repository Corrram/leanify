import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Amalgamation of the images of local preimages.
Regenerate the pin with

    lake exe leanify prepare tests/GapImageSieveAmalgamationValues/article.tex --lean tests/GapImageSieveAmalgamationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImageSieveAmalgamationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImageSieveAmalgamationValues "article.tex" "fnv1a64:e8f62f2bb7fc4d92" with GapImageSieveAmalgamationValues.vocabulary
