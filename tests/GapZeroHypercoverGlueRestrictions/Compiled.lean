import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a map glued on a zero hypercover.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroHypercoverGlueRestrictions/article.tex --lean tests/GapZeroHypercoverGlueRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroHypercoverGlueRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroHypercoverGlueRestrictions "article.tex" "fnv1a64:d8238148d71130a6" with GapZeroHypercoverGlueRestrictions.vocabulary
