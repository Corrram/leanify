import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of sequences that are given by first values and a step or a formula, of what their index is in
later sentences, and of ranges behind several definitions (docs/writing.md, "Definitions"). After
editing the article, run

    lake exe leanify prepare tests/NaturalSequences/article.tex --lean tests/NaturalSequences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and four fields. -/
def NaturalSequences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "series", "realsets", "realfunctions"]

#leanify_article NaturalSequences "article.tex" "fnv1a64:fcc000742dd6bd29" with NaturalSequences.vocabulary
