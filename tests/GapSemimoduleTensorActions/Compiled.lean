import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensoring semimodule endomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemimoduleTensorActions/article.tex --lean tests/GapSemimoduleTensorActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemimoduleTensorActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemimoduleTensorActions "article.tex" "fnv1a64:fe30bca1625604ba" with GapSemimoduleTensorActions.vocabulary
