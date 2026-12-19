import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Enumerating walks of bounded length.
Regenerate the pin with

    lake exe leanify prepare tests/GapWalkEnumeration/article.tex --lean tests/GapWalkEnumeration/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWalkEnumeration.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWalkEnumeration "article.tex" "fnv1a64:7a7fa5e9006d1e5f" with GapWalkEnumeration.vocabulary
