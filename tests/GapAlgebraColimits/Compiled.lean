import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Algebra colimits and presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraColimits/article.tex --lean tests/GapAlgebraColimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraColimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraColimits "article.tex" "fnv1a64:ff63b293d07f39ca" with GapAlgebraColimits.vocabulary
