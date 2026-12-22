import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Endpoints of bounded below cochain complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundedCochainEndpoints/article.tex --lean tests/GapBoundedCochainEndpoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundedCochainEndpoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundedCochainEndpoints "article.tex" "fnv1a64:db4342acc6fa885e" with GapBoundedCochainEndpoints.vocabulary
