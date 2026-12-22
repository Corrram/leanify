import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Open subdiagrams and gluing.
Regenerate the pin with

    lake exe leanify prepare tests/GapOpenImmersionDiagrams/article.tex --lean tests/GapOpenImmersionDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOpenImmersionDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOpenImmersionDiagrams "article.tex" "fnv1a64:ff19303f78c5cbea" with GapOpenImmersionDiagrams.vocabulary
