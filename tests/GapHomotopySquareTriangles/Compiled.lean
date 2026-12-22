import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Triangles from homotopy commutative squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomotopySquareTriangles/article.tex --lean tests/GapHomotopySquareTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomotopySquareTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomotopySquareTriangles "article.tex" "fnv1a64:ae802f7174392eb6" with GapHomotopySquareTriangles.vocabulary
