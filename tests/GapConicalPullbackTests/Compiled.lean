import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conical and weighted limits.
Regenerate the pin with

    lake exe leanify prepare tests/GapConicalPullbackTests/article.tex --lean tests/GapConicalPullbackTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConicalPullbackTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConicalPullbackTests "article.tex" "fnv1a64:eae6d756d1ba19a6" with GapConicalPullbackTests.vocabulary
