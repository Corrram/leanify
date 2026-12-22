import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The legs of an extended cocone.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedCoconeLegValues/article.tex --lean tests/GapExtendedCoconeLegValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedCoconeLegValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedCoconeLegValues "article.tex" "fnv1a64:8c3722b3aed8b623" with GapExtendedCoconeLegValues.vocabulary
