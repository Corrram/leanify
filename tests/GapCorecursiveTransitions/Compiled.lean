import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Terminal and continuing computations.
Regenerate the pin with

    lake exe leanify prepare tests/GapCorecursiveTransitions/article.tex --lean tests/GapCorecursiveTransitions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCorecursiveTransitions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCorecursiveTransitions "article.tex" "fnv1a64:4ed59aad16b186e9" with GapCorecursiveTransitions.vocabulary
