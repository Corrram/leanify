import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

Exponents, factorials and roots of brackets. Regenerate the pin with

    lake exe leanify prepare tests/BracketPowers/article.tex --lean tests/BracketPowers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def BracketPowers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article BracketPowers "article.tex" "fnv1a64:97b5ce5e97ca5964" with BracketPowers.vocabulary
