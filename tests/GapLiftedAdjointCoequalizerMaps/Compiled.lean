import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The reflexive coequalizer defining a lifted left adjoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedAdjointCoequalizerMaps/article.tex --lean tests/GapLiftedAdjointCoequalizerMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedAdjointCoequalizerMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedAdjointCoequalizerMaps "article.tex" "fnv1a64:b539a07a388f92a4" with GapLiftedAdjointCoequalizerMaps.vocabulary
