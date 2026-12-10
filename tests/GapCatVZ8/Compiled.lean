import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (full Mathlib support, batch VZ, checkpoint 3) said through the categories, functors and classes of batch U: the conditions of Beck's monadicity and comonadicity theorems (coequalizers of split pairs and of reflexive pairs, equalizers of cosplit and coreflexive pairs), the solution set condition, functors preserving connected objects and Kan extensions, the class of objects a functor sends to zero objects, the injective, surjective and bijective morphisms of a concrete category, the epimorphisms with injective kernels of an abelian category, finitely presentable morphisms, and classes of morphisms stable under infinite compositions.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatVZ8/article.tex --lean tests/GapCatVZ8/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatVZ8.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatVZ8 "article.tex" "fnv1a64:c3a3602351b0d7b8" with GapCatVZ8.vocabulary
