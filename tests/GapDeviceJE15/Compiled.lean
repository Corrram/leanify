import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 2): homological functors and images of spectral objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE15/article.tex --lean tests/GapDeviceJE15/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE15.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE15 "article.tex" "fnv1a64:8669aa98f29396ba" with GapDeviceJE15.vocabulary
