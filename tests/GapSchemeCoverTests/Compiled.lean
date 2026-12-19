import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Zariski locality on open covers.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeCoverTests/article.tex --lean tests/GapSchemeCoverTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeCoverTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeCoverTests "article.tex" "fnv1a64:b3b3692bb03fa7bc" with GapSchemeCoverTests.vocabulary
