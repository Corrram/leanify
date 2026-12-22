import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kummer automorphisms and roots of unity.
Regenerate the pin with

    lake exe leanify prepare tests/GapKummerAutomorphisms/article.tex --lean tests/GapKummerAutomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKummerAutomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKummerAutomorphisms "article.tex" "fnv1a64:0b7d785c968a997b" with GapKummerAutomorphisms.vocabulary
