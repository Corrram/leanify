import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presentations of isomorphic algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapIsomorphicAlgebraPresentations/article.tex --lean tests/GapIsomorphicAlgebraPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIsomorphicAlgebraPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIsomorphicAlgebraPresentations "article.tex" "fnv1a64:545f7b5c7823242b" with GapIsomorphicAlgebraPresentations.vocabulary
