import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the field `types`: notions that the article defines for relations, operations, subsets and maps, sums and products over finite sets, sets of relations and of maps, and families of objects. After editing `article.tex`, run

    lake exe leanify prepare tests/TypeNotions/article.tex --lean tests/TypeNotions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeNotions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeNotions "article.tex" "fnv1a64:48a1e6a26dcb82d4" with TypeNotions.vocabulary
