import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering left exact functors into abelian groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExactGroupReconstructions/article.tex --lean tests/GapLeftExactGroupReconstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExactGroupReconstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExactGroupReconstructions "article.tex" "fnv1a64:28f27b367e74969b" with GapLeftExactGroupReconstructions.vocabulary
