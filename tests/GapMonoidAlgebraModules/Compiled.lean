import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): From monoid algebra modules to representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidAlgebraModules/article.tex --lean tests/GapMonoidAlgebraModules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidAlgebraModules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidAlgebraModules "article.tex" "fnv1a64:341f36b35f993fa8" with GapMonoidAlgebraModules.vocabulary
