import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition of right extension triangles.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExtensionPostcomposition/article.tex --lean tests/GapRightExtensionPostcomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExtensionPostcomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExtensionPostcomposition "article.tex" "fnv1a64:98541bf8285a8ecf" with GapRightExtensionPostcomposition.vocabulary
