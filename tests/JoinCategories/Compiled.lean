import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

Categories that the vocabulary builds from two categories, or from a category that it has built.
Regenerate the pin with

    lake exe leanify prepare tests/JoinCategories/article.tex --lean tests/JoinCategories/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def JoinCategories.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article JoinCategories "article.tex" "fnv1a64:b7264460d18a3ef8" with JoinCategories.vocabulary
