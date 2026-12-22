import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Roots of unity and Kummer automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapKummerAutomorphismParameters/article.tex --lean tests/GapKummerAutomorphismParameters/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKummerAutomorphismParameters.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKummerAutomorphismParameters "article.tex" "fnv1a64:5c354fc44c9dd57e" with GapKummerAutomorphismParameters.vocabulary
