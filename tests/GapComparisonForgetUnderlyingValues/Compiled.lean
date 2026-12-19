import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying functor of the comparison with algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapComparisonForgetUnderlyingValues/article.tex --lean tests/GapComparisonForgetUnderlyingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComparisonForgetUnderlyingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComparisonForgetUnderlyingValues "article.tex" "fnv1a64:44c5660c100c452d" with GapComparisonForgetUnderlyingValues.vocabulary
