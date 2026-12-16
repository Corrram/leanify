import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

Objects that a result binds and does not name again, equations of two morphisms, and exponents
after a bracket. Regenerate the pin with

    lake exe leanify prepare tests/BoundObjects/article.tex --lean tests/BoundObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def BoundObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article BoundObjects "article.tex" "fnv1a64:71c186aa374a41e5" with BoundObjects.vocabulary
