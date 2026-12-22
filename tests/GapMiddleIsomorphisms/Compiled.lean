import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Middle groups and transvection data.
Regenerate the pin with

    lake exe leanify prepare tests/GapMiddleIsomorphisms/article.tex --lean tests/GapMiddleIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMiddleIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMiddleIsomorphisms "article.tex" "fnv1a64:c71fea2bffa0481d" with GapMiddleIsomorphisms.vocabulary
