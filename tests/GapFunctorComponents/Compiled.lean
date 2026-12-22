import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorComponents/article.tex --lean tests/GapFunctorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorComponents "article.tex" "fnv1a64:d3ac8961517506fc" with GapFunctorComponents.vocabulary
