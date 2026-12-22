import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of vertex maps in a diagram of cocones.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoconeDiagramComposition/article.tex --lean tests/GapCoconeDiagramComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoconeDiagramComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoconeDiagramComposition "article.tex" "fnv1a64:f199e9c8a3a2427d" with GapCoconeDiagramComposition.vocabulary
