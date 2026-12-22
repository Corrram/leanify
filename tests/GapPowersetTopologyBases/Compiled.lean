import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Power set bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapPowersetTopologyBases/article.tex --lean tests/GapPowersetTopologyBases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPowersetTopologyBases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPowersetTopologyBases "article.tex" "fnv1a64:d81d068ed6870989" with GapPowersetTopologyBases.vocabulary
