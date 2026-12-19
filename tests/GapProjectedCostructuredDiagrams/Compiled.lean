import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projecting a costructured arrow diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectedCostructuredDiagrams/article.tex --lean tests/GapProjectedCostructuredDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectedCostructuredDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectedCostructuredDiagrams "article.tex" "fnv1a64:c158025f1f65c5d7" with GapProjectedCostructuredDiagrams.vocabulary
