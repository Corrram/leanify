import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a map glued on a one hypercover.
Regenerate the pin with

    lake exe leanify prepare tests/GapOneHypercoverGlueRestrictions/article.tex --lean tests/GapOneHypercoverGlueRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOneHypercoverGlueRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOneHypercoverGlueRestrictions "article.tex" "fnv1a64:7f80f623dd157e36" with GapOneHypercoverGlueRestrictions.vocabulary
