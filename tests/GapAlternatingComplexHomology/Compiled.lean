import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homology of the alternating constant complex.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlternatingComplexHomology/article.tex --lean tests/GapAlternatingComplexHomology/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlternatingComplexHomology.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlternatingComplexHomology "article.tex" "fnv1a64:783ab0c1f245c317" with GapAlternatingComplexHomology.vocabulary
