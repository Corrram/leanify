import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

Objects that a result binds and does not name again, and equations of two morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/BoundObjects/article.tex --lean tests/BoundObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def BoundObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article BoundObjects "article.tex" "fnv1a64:3c81f7431bc1d68f" with BoundObjects.vocabulary
