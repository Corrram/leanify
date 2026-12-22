import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functions of finite Archimedean classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteClassRules/article.tex --lean tests/GapFiniteClassRules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteClassRules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteClassRules "article.tex" "fnv1a64:b1588bad1f4486ca" with GapFiniteClassRules.vocabulary
