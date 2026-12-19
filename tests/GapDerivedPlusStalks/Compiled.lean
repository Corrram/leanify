import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Stalks and localization in the bounded below derived category.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerivedPlusStalks/article.tex --lean tests/GapDerivedPlusStalks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerivedPlusStalks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerivedPlusStalks "article.tex" "fnv1a64:6e061b5b361a6984" with GapDerivedPlusStalks.vocabulary
