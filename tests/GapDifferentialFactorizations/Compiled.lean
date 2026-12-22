import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps through cycles and quotients by boundaries.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialFactorizations/article.tex --lean tests/GapDifferentialFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialFactorizations "article.tex" "fnv1a64:4bd9a4d1dc079136" with GapDifferentialFactorizations.vocabulary
