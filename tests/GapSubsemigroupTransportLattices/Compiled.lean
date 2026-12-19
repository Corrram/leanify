import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of subsemigroup joins and meets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubsemigroupTransportLattices/article.tex --lean tests/GapSubsemigroupTransportLattices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubsemigroupTransportLattices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubsemigroupTransportLattices "article.tex" "fnv1a64:da24ba03d484da2e" with GapSubsemigroupTransportLattices.vocabulary
