import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Horizontal, vertical and product lines.
Regenerate the pin with

    lake exe leanify prepare tests/GapCombinatorialLines/article.tex --lean tests/GapCombinatorialLines/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCombinatorialLines.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCombinatorialLines "article.tex" "fnv1a64:01bb7ac567b0f9ca" with GapCombinatorialLines.vocabulary
