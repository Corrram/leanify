import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity maps of long cohomology sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafLongSequenceIdentities/article.tex --lean tests/GapSheafLongSequenceIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafLongSequenceIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafLongSequenceIdentities "article.tex" "fnv1a64:351f4793f0f73843" with GapSheafLongSequenceIdentities.vocabulary
