import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Quotients and zero loci.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectrumZeroLocusComparisons/article.tex --lean tests/GapSpectrumZeroLocusComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectrumZeroLocusComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectrumZeroLocusComparisons "article.tex" "fnv1a64:dfdbec927d3d1b80" with GapSpectrumZeroLocusComparisons.vocabulary
