import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scaling an adjoined root.
Regenerate the pin with

    lake exe leanify prepare tests/GapRootScalingAutomorphisms/article.tex --lean tests/GapRootScalingAutomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRootScalingAutomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRootScalingAutomorphisms "article.tex" "fnv1a64:a55aaf6aae571282" with GapRootScalingAutomorphisms.vocabulary
