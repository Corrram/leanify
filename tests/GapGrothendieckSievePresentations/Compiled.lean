import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the presentation of the covering sieves.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckSievePresentations/article.tex --lean tests/GapGrothendieckSievePresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckSievePresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckSievePresentations "article.tex" "fnv1a64:0c9710296a2f6d7a" with GapGrothendieckSievePresentations.vocabulary
