import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representatives and generic points.
Regenerate the pin with

    lake exe leanify prepare tests/GapRationalGenericPoints/article.tex --lean tests/GapRationalGenericPoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRationalGenericPoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRationalGenericPoints "article.tex" "fnv1a64:1fd635a3f7014a91" with GapRationalGenericPoints.vocabulary
