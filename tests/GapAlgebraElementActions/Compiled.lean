import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Group actions on algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraElementActions/article.tex --lean tests/GapAlgebraElementActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraElementActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraElementActions "article.tex" "fnv1a64:6276741dae9e88b7" with GapAlgebraElementActions.vocabulary
