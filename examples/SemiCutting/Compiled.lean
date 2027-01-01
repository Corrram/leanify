import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def SemiCutting.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article SemiCutting "article.tex" "fnv1a64:21a0fe822304b53b" with SemiCutting.vocabulary
