import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universe reduction for monoid diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonCatReduction/article.tex --lean tests/GapMonCatReduction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonCatReduction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonCatReduction "article.tex" "fnv1a64:132e040660f0f220" with GapMonCatReduction.vocabulary
