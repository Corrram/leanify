import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The induced isomorphism in the full subcategory closed under limits of a fixed shape.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitClosureTransport/article.tex --lean tests/GapLimitClosureTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitClosureTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitClosureTransport "article.tex" "fnv1a64:eeac5f7475cbe701" with GapLimitClosureTransport.vocabulary
