import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Counits and categorical isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedCounits/article.tex --lean tests/GapTransportedCounits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedCounits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedCounits "article.tex" "fnv1a64:d35e73fba94ce658" with GapTransportedCounits.vocabulary
