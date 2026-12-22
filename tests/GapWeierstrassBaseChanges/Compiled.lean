import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reduction and identity change of scalars.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeierstrassBaseChanges/article.tex --lean tests/GapWeierstrassBaseChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeierstrassBaseChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeierstrassBaseChanges "article.tex" "fnv1a64:80748e6b6b997bb1" with GapWeierstrassBaseChanges.vocabulary
