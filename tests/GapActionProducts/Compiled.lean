import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products of equivariant maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionProducts/article.tex --lean tests/GapActionProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionProducts "article.tex" "fnv1a64:80d293588b5f6be1" with GapActionProducts.vocabulary
