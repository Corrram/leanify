import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting and transporting derivations.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerivationTransport/article.tex --lean tests/GapDerivationTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerivationTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerivationTransport "article.tex" "fnv1a64:b2a14278732d453e" with GapDerivationTransport.vocabulary
