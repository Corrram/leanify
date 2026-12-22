import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through derived functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerivedFactorizations/article.tex --lean tests/GapDerivedFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerivedFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerivedFactorizations "article.tex" "fnv1a64:af50737c8a9d89e9" with GapDerivedFactorizations.vocabulary
