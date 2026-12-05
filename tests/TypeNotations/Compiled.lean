import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the field `types`: operations, relations and notation that the article defines, and variables and notations of the running text. After editing `article.tex`, run

    lake exe leanify prepare tests/TypeNotations/article.tex --lean tests/TypeNotations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeNotations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeNotations "article.tex" "fnv1a64:31588a30c6159792" with TypeNotations.vocabulary
