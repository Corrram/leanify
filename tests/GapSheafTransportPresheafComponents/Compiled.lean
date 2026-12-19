import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The presheaf comparison underlying sheaf transport.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafTransportPresheafComponents/article.tex --lean tests/GapSheafTransportPresheafComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafTransportPresheafComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafTransportPresheafComponents "article.tex" "fnv1a64:9d3b5f0505ef786f" with GapSheafTransportPresheafComponents.vocabulary
