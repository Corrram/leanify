import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension along a dense functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseSiteExtensions/article.tex --lean tests/GapDenseSiteExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseSiteExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseSiteExtensions "article.tex" "fnv1a64:dbe2b66841973bf3" with GapDenseSiteExtensions.vocabulary
