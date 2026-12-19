import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representing a sheaf by gluing open charts.
Regenerate the pin with

    lake exe leanify prepare tests/GapOpenChartRepresentability/article.tex --lean tests/GapOpenChartRepresentability/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOpenChartRepresentability.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOpenChartRepresentability "article.tex" "fnv1a64:0398fe0d9367546d" with GapOpenChartRepresentability.vocabulary
