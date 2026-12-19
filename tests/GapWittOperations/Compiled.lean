import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Powers and multiples of Witt vectors.
Regenerate the pin with

    lake exe leanify prepare tests/GapWittOperations/article.tex --lean tests/GapWittOperations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWittOperations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWittOperations "article.tex" "fnv1a64:f94a9aa701623930" with GapWittOperations.vocabulary
