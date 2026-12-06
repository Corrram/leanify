import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the field `types`: a subset of a type as the domain and the codomain of maps, and as a type of its own. After editing `article.tex`, run

    lake exe leanify prepare tests/TypeDomains/article.tex --lean tests/TypeDomains/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeDomains.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeDomains "article.tex" "fnv1a64:296ec9a69d3fbe6f" with TypeDomains.vocabulary
