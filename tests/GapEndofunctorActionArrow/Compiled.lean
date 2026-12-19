import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An endofunctor induces a functorial action on arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndofunctorActionArrow/article.tex --lean tests/GapEndofunctorActionArrow/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndofunctorActionArrow.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndofunctorActionArrow "article.tex" "fnv1a64:6434a8b977975e8c" with GapEndofunctorActionArrow.vocabulary
