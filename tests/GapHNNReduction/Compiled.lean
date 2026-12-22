import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reducing signed letters in HNN extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapHNNReduction/article.tex --lean tests/GapHNNReduction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHNNReduction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHNNReduction "article.tex" "fnv1a64:1fe0ff76a912ad16" with GapHNNReduction.vocabulary
