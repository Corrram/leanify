import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections of dependent sums and inverse equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapSectionsAndInverses/article.tex --lean tests/GapSectionsAndInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSectionsAndInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSectionsAndInverses "article.tex" "fnv1a64:9f76b4b2b19e75cb" with GapSectionsAndInverses.vocabulary
