import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Classes of related unordered pairs.
Regenerate the pin with

    lake exe leanify prepare tests/GapSymmetricPairFibers/article.tex --lean tests/GapSymmetricPairFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSymmetricPairFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSymmetricPairFibers "article.tex" "fnv1a64:2acbf5fc557430ec" with GapSymmetricPairFibers.vocabulary
