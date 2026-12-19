import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ratios of nonzero values.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonzeroValueRatios/article.tex --lean tests/GapNonzeroValueRatios/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonzeroValueRatios.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonzeroValueRatios "article.tex" "fnv1a64:f752fbc56993bb96" with GapNonzeroValueRatios.vocabulary
