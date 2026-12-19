import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A singleton diagram contains only its chosen object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleObjectDirectedDiagrams/article.tex --lean tests/GapSingleObjectDirectedDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleObjectDirectedDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleObjectDirectedDiagrams "article.tex" "fnv1a64:6b516a8432326ce9" with GapSingleObjectDirectedDiagrams.vocabulary
