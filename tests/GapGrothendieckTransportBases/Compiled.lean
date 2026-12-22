import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport along an isomorphism of base objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckTransportBases/article.tex --lean tests/GapGrothendieckTransportBases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckTransportBases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckTransportBases "article.tex" "fnv1a64:2ac14ad2bc63ed15" with GapGrothendieckTransportBases.vocabulary
