import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Encoding and decoding words.
Regenerate the pin with

    lake exe leanify prepare tests/GapListEncodingData/article.tex --lean tests/GapListEncodingData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapListEncodingData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapListEncodingData "article.tex" "fnv1a64:34e6832251f439c6" with GapListEncodingData.vocabulary
