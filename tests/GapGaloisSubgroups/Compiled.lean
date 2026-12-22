import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Galois correspondence and disjointness.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisSubgroups/article.tex --lean tests/GapGaloisSubgroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisSubgroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisSubgroups "article.tex" "fnv1a64:cffa69112eaed028" with GapGaloisSubgroups.vocabulary
