import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Change of codomain.
Regenerate the pin with

    lake exe leanify prepare tests/GapDomainActionTransport/article.tex --lean tests/GapDomainActionTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDomainActionTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDomainActionTransport "article.tex" "fnv1a64:73e9708b6b5020cb" with GapDomainActionTransport.vocabulary
