import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 4): monomorphisms into an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD58/article.tex --lean tests/GapCatJD58/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD58.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD58 "article.tex" "fnv1a64:7a385e42c68194fd" with GapCatJD58.vocabulary
