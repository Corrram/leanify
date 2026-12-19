import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Automorphisms fixing intermediate fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapFixingAutomorphisms/article.tex --lean tests/GapFixingAutomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFixingAutomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFixingAutomorphisms "article.tex" "fnv1a64:3d5fa4273d33f586" with GapFixingAutomorphisms.vocabulary
