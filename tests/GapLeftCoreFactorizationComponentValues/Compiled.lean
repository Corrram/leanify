import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Core factorization under precomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftCoreFactorizationComponentValues/article.tex --lean tests/GapLeftCoreFactorizationComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftCoreFactorizationComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftCoreFactorizationComponentValues "article.tex" "fnv1a64:26900acc060be7ab" with GapLeftCoreFactorizationComponentValues.vocabulary
