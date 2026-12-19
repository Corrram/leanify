import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Catalan and Schroder coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnumerativeSeries/article.tex --lean tests/GapEnumerativeSeries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnumerativeSeries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnumerativeSeries "article.tex" "fnv1a64:1a6ea142d25246bf" with GapEnumerativeSeries.vocabulary
