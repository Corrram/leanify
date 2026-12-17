import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Common denominators.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionDiagrams/article.tex --lean tests/GapFractionDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionDiagrams "article.tex" "fnv1a64:526fc617b16d1a8b" with GapFractionDiagrams.vocabulary
