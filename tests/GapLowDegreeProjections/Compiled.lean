import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Surjectivity of low-degree homology projections.
Regenerate the pin with

    lake exe leanify prepare tests/GapLowDegreeProjections/article.tex --lean tests/GapLowDegreeProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLowDegreeProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLowDegreeProjections "article.tex" "fnv1a64:1f14956a111ec442" with GapLowDegreeProjections.vocabulary
