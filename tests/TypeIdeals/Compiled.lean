import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the field `types`: ideals, subrings and units of a ring that a sentence binds, words about ideals, orders and the characteristic, sums and products of subsets, sets and maps, and a vector space whose field is not named. After editing `article.tex`, run

    lake exe leanify prepare tests/TypeIdeals/article.tex --lean tests/TypeIdeals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeIdeals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeIdeals "article.tex" "fnv1a64:c7e1f449114643c2" with TypeIdeals.vocabulary
