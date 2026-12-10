import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations said through the devices of batch U: colimits said by their point (van Kampen and universal colimits).
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceX7/article.tex --lean tests/GapDeviceX7/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceX7.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceX7 "article.tex" "fnv1a64:3193e8d94310c783" with GapDeviceX7.vocabulary
