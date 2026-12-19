import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): From representations to modules over the group algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationAlgebraModules/article.tex --lean tests/GapRepresentationAlgebraModules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationAlgebraModules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationAlgebraModules "article.tex" "fnv1a64:5ba5a3dd102943a9" with GapRepresentationAlgebraModules.vocabulary
