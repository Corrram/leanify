import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical generators in polynomial quotients.
Regenerate the pin with

    lake exe leanify prepare tests/GapRootQuotientGenerators/article.tex --lean tests/GapRootQuotientGenerators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRootQuotientGenerators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRootQuotientGenerators "article.tex" "fnv1a64:c2644f392cfc7c83" with GapRootQuotientGenerators.vocabulary
