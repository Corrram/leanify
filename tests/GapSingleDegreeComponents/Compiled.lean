import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of maps to and from concentrated complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleDegreeComponents/article.tex --lean tests/GapSingleDegreeComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleDegreeComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleDegreeComponents "article.tex" "fnv1a64:38f9f4d3cd302472" with GapSingleDegreeComponents.vocabulary
