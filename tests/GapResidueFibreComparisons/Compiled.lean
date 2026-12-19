import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fibres over isomorphic residue fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapResidueFibreComparisons/article.tex --lean tests/GapResidueFibreComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResidueFibreComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResidueFibreComparisons "article.tex" "fnv1a64:1422821bc1c96e16" with GapResidueFibreComparisons.vocabulary
