import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The map to the base after changing a costructured comma object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredCommaValues/article.tex --lean tests/GapCostructuredCommaValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredCommaValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredCommaValues "article.tex" "fnv1a64:1c98806a79fed0f0" with GapCostructuredCommaValues.vocabulary
