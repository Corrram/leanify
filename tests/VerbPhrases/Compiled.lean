import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

Verbs of the vocabulary with their complements, objects that a result binds and does not name
again, and equations of two morphisms. Regenerate the pin with

    lake exe leanify prepare tests/VerbPhrases/article.tex --lean tests/VerbPhrases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `types` and `complex`. -/
def VerbPhrases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article VerbPhrases "article.tex" "fnv1a64:c5ee17c31985224e" with VerbPhrases.vocabulary
