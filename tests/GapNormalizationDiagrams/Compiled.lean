import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integral closures and normalization charts.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalizationDiagrams/article.tex --lean tests/GapNormalizationDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalizationDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalizationDiagrams "article.tex" "fnv1a64:f659b734f1e4db90" with GapNormalizationDiagrams.vocabulary
