import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Flat homomorphisms and ranks at prime ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapFlatRankTransport/article.tex --lean tests/GapFlatRankTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFlatRankTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFlatRankTransport "article.tex" "fnv1a64:adca6165f32ed4cd" with GapFlatRankTransport.vocabulary
