import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward pith comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapPithPseudofunctorHomValues/article.tex --lean tests/GapPithPseudofunctorHomValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPithPseudofunctorHomValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPithPseudofunctorHomValues "article.tex" "fnv1a64:f784edd798e2b4d7" with GapPithPseudofunctorHomValues.vocabulary
