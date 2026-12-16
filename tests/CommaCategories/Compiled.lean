import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

Categories that the vocabulary builds from several categories, functors and objects, or from a category that it has built.
Regenerate the pin with

    lake exe leanify prepare tests/CommaCategories/article.tex --lean tests/CommaCategories/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def CommaCategories.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article CommaCategories "article.tex" "fnv1a64:709465918336687b" with CommaCategories.vocabulary
