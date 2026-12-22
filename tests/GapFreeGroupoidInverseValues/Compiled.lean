import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse arrows in the free groupoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupoidInverseValues/article.tex --lean tests/GapFreeGroupoidInverseValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupoidInverseValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupoidInverseValues "article.tex" "fnv1a64:4f781337f3030e9f" with GapFreeGroupoidInverseValues.vocabulary
