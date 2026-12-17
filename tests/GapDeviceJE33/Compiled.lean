import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 3): complexes concentrated in one degree up to homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE33/article.tex --lean tests/GapDeviceJE33/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE33.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE33 "article.tex" "fnv1a64:c08a26b7d059142e" with GapDeviceJE33.vocabulary
