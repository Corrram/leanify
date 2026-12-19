import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition with the identity on an irreducible scheme.
Regenerate the pin with

    lake exe leanify prepare tests/GapRationalIdentityComposition/article.tex --lean tests/GapRationalIdentityComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRationalIdentityComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRationalIdentityComposition "article.tex" "fnv1a64:bdb2f8c34dd9cbf8" with GapRationalIdentityComposition.vocabulary
