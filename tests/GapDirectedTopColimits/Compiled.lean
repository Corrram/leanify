import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The colimit obtained by adjoining a top element.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectedTopColimits/article.tex --lean tests/GapDirectedTopColimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectedTopColimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectedTopColimits "article.tex" "fnv1a64:b3aaa90910fcac2e" with GapDirectedTopColimits.vocabulary
