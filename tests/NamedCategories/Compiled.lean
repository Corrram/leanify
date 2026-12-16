import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

Functors between named categories, their adjoints, and properties of the named categories.
Regenerate the pin with

    lake exe leanify prepare tests/NamedCategories/article.tex --lean tests/NamedCategories/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def NamedCategories.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article NamedCategories "article.tex" "fnv1a64:e93824774e4605ea" with NamedCategories.vocabulary
