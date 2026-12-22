import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition and sheafification.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafificationTests/article.tex --lean tests/GapSheafificationTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafificationTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafificationTests "article.tex" "fnv1a64:92327f4df28720c4" with GapSheafificationTests.vocabulary
