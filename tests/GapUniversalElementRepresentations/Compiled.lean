import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representations by universal elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalElementRepresentations/article.tex --lean tests/GapUniversalElementRepresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalElementRepresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalElementRepresentations "article.tex" "fnv1a64:13894c77ac592620" with GapUniversalElementRepresentations.vocabulary
