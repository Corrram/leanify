import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Decoding values built from encodable types.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompositeDecoding/article.tex --lean tests/GapCompositeDecoding/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompositeDecoding.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompositeDecoding "article.tex" "fnv1a64:4b0e232133148b1a" with GapCompositeDecoding.vocabulary
