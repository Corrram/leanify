import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

Objects and morphisms of a category, in words.
Regenerate the pin with

    lake exe leanify prepare tests/ObjectPhrases/article.tex --lean tests/ObjectPhrases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def ObjectPhrases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article ObjectPhrases "article.tex" "fnv1a64:3193b6ba3cb5eca2" with ObjectPhrases.vocabulary
