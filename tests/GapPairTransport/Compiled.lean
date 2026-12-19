import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Substitution along pair equalities.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairTransport/article.tex --lean tests/GapPairTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairTransport "article.tex" "fnv1a64:9505279f193785c0" with GapPairTransport.vocabulary
