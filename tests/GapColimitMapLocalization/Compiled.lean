import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inversion of the induced map on colimits after localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitMapLocalization/article.tex --lean tests/GapColimitMapLocalization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitMapLocalization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitMapLocalization "article.tex" "fnv1a64:de1ccd8e0d3cf653" with GapColimitMapLocalization.vocabulary
