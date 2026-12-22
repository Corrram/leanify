import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction along the basis filtration.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraicFiltrationEmbeddings/article.tex --lean tests/GapAlgebraicFiltrationEmbeddings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraicFiltrationEmbeddings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraicFiltrationEmbeddings "article.tex" "fnv1a64:4fbb5b7379279f11" with GapAlgebraicFiltrationEmbeddings.vocabulary
