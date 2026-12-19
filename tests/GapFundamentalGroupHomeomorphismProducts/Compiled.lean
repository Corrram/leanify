import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products under the homeomorphism with the automorphism group.
Regenerate the pin with

    lake exe leanify prepare tests/GapFundamentalGroupHomeomorphismProducts/article.tex --lean tests/GapFundamentalGroupHomeomorphismProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFundamentalGroupHomeomorphismProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFundamentalGroupHomeomorphismProducts "article.tex" "fnv1a64:7071ddbff8e6666c" with GapFundamentalGroupHomeomorphismProducts.vocabulary
