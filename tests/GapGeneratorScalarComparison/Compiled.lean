import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial rings under change of scalars.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneratorScalarComparison/article.tex --lean tests/GapGeneratorScalarComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneratorScalarComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneratorScalarComparison "article.tex" "fnv1a64:798fca744e14386d" with GapGeneratorScalarComparison.vocabulary
