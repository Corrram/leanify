import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a section extended by density.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseSectionRestriction/article.tex --lean tests/GapDenseSectionRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseSectionRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseSectionRestriction "article.tex" "fnv1a64:b8a70ada1ada01df" with GapDenseSectionRestriction.vocabulary
