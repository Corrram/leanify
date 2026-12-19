import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The base component of a morphism between transformations of cospans.
Regenerate the pin with

    lake exe leanify prepare tests/GapCospanBaseTransformation/article.tex --lean tests/GapCospanBaseTransformation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCospanBaseTransformation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCospanBaseTransformation "article.tex" "fnv1a64:aae2861e3312bfd9" with GapCospanBaseTransformation.vocabulary
