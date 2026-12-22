import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The degree zero left derived comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveDegreeZeroComponents/article.tex --lean tests/GapProjectiveDegreeZeroComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveDegreeZeroComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveDegreeZeroComponents "article.tex" "fnv1a64:6394c5ab92889234" with GapProjectiveDegreeZeroComponents.vocabulary
