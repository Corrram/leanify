import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering the under arrow of a comma object.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderCommaProjections/article.tex --lean tests/GapUnderCommaProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderCommaProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderCommaProjections "article.tex" "fnv1a64:1d8a07079c2975ba" with GapUnderCommaProjections.vocabulary
