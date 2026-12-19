import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of the automorphism and endomorphism identifications.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisSystemAutomorphismValues/article.tex --lean tests/GapGaloisSystemAutomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisSystemAutomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisSystemAutomorphismValues "article.tex" "fnv1a64:7aa09afb56a2bd8d" with GapGaloisSystemAutomorphismValues.vocabulary
