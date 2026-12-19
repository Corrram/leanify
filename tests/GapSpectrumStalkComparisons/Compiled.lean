import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Stalks and sections of the structure sheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectrumStalkComparisons/article.tex --lean tests/GapSpectrumStalkComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectrumStalkComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectrumStalkComparisons "article.tex" "fnv1a64:6b517a0fd2c9997a" with GapSpectrumStalkComparisons.vocabulary
