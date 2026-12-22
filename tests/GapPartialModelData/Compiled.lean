import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Partial isomorphisms of structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartialModelData/article.tex --lean tests/GapPartialModelData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartialModelData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartialModelData "article.tex" "fnv1a64:be125e19fb5c49c2" with GapPartialModelData.vocabulary
