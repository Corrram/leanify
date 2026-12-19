import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Letterwise images of regular expressions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularExpressionConstructors/article.tex --lean tests/GapRegularExpressionConstructors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularExpressionConstructors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularExpressionConstructors "article.tex" "fnv1a64:a0ce9bbaafb99ffd" with GapRegularExpressionConstructors.vocabulary
