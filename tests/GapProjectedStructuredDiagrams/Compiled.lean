import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projecting a structured arrow diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectedStructuredDiagrams/article.tex --lean tests/GapProjectedStructuredDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectedStructuredDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectedStructuredDiagrams "article.tex" "fnv1a64:97cbb01031a697d9" with GapProjectedStructuredDiagrams.vocabulary
