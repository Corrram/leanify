import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the field `types`: the product of two types: pairs, components, and maps on and into a product. After editing `article.tex`, run

    lake exe leanify prepare tests/TypeProducts/article.tex --lean tests/TypeProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeProducts "article.tex" "fnv1a64:d3ef31d62dc0023d" with TypeProducts.vocabulary
