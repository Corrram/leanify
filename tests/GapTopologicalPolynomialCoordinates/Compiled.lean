import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates on polynomial homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapTopologicalPolynomialCoordinates/article.tex --lean tests/GapTopologicalPolynomialCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTopologicalPolynomialCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTopologicalPolynomialCoordinates "article.tex" "fnv1a64:2065e24c0677511a" with GapTopologicalPolynomialCoordinates.vocabulary
