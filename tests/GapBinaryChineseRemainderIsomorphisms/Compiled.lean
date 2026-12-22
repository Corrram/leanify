import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Chinese remainder isomorphism for two ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryChineseRemainderIsomorphisms/article.tex --lean tests/GapBinaryChineseRemainderIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryChineseRemainderIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryChineseRemainderIsomorphisms "article.tex" "fnv1a64:d674f00d99e4333a" with GapBinaryChineseRemainderIsomorphisms.vocabulary
