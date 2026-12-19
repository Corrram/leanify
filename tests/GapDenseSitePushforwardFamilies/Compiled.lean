import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of sections pushed to an image cover.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseSitePushforwardFamilies/article.tex --lean tests/GapDenseSitePushforwardFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseSitePushforwardFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseSitePushforwardFamilies "article.tex" "fnv1a64:a24acc4d302978da" with GapDenseSitePushforwardFamilies.vocabulary
