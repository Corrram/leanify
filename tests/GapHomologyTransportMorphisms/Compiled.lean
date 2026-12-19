import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of homology along short complex morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologyTransportMorphisms/article.tex --lean tests/GapHomologyTransportMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologyTransportMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologyTransportMorphisms "article.tex" "fnv1a64:1cf21b11d92d6afa" with GapHomologyTransportMorphisms.vocabulary
