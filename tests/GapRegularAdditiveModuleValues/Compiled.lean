import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the regular additive module recovers its monoid object.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularAdditiveModuleValues/article.tex --lean tests/GapRegularAdditiveModuleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularAdditiveModuleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularAdditiveModuleValues "article.tex" "fnv1a64:b5c1e973f941a471" with GapRegularAdditiveModuleValues.vocabulary
