import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Points and open covers of schemes.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemePointTests/article.tex --lean tests/GapSchemePointTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemePointTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemePointTests "article.tex" "fnv1a64:fc2b5076f9bd5010" with GapSchemePointTests.vocabulary
