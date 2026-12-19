import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forks of resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapResolutionForkFactorizations/article.tex --lean tests/GapResolutionForkFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResolutionForkFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResolutionForkFactorizations "article.tex" "fnv1a64:9619a64c0747d4a5" with GapResolutionForkFactorizations.vocabulary
