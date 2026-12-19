import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection of a chosen binary cone.
Regenerate the pin with

    lake exe leanify prepare tests/GapCofilteredConeLegValues/article.tex --lean tests/GapCofilteredConeLegValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCofilteredConeLegValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCofilteredConeLegValues "article.tex" "fnv1a64:814da30b786314cd" with GapCofilteredConeLegValues.vocabulary
