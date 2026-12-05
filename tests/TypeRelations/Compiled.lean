import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the field `types`: the quotient of a type by an equivalence relation, of the vocabulary and of the article. After editing `article.tex`, run

    lake exe leanify prepare tests/TypeRelations/article.tex --lean tests/TypeRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeRelations "article.tex" "fnv1a64:41af7d92ac20b8e1" with TypeRelations.vocabulary
