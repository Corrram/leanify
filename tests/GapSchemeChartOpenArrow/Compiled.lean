import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The overlap inclusion of glued schemes is an open immersion.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeChartOpenArrow/article.tex --lean tests/GapSchemeChartOpenArrow/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeChartOpenArrow.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeChartOpenArrow "article.tex" "fnv1a64:4f4986069f8bd558" with GapSchemeChartOpenArrow.vocabulary
