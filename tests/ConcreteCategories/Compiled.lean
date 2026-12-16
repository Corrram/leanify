import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

Categories of the vocabulary that a sentence names, at the ends of functors.
Regenerate the pin with

    lake exe leanify prepare tests/ConcreteCategories/article.tex --lean tests/ConcreteCategories/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def ConcreteCategories.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article ConcreteCategories "article.tex" "fnv1a64:6bfc85850df297c2" with ConcreteCategories.vocabulary
