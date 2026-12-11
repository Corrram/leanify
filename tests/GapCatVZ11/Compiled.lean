import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The product of two categories of the article, written $C\times D$, as the product that the reading builds and the Lean statement writes as Mathlib's `C × D`, with the category of the pairs of morphisms (full Mathlib support, batch VZ, checkpoint 6): its objects are the pairs (`(c,d)`, `X_1`, `X_2`), a morphism has components (`f_1`, `f_2`) and two morphisms make a pair (`(f,g)`), two functors have a product (`F\times G`, from `A\times B` to `C\times D`) and two functors with one domain a pair (`(F,G)`). Then the rows of the ledger that need it: the two projection functors, the diagonal functor, and the triple tensor products of a monoidal category, associated to the left and to the right, as functors on `C\times(C\times C)`.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatVZ11/article.tex --lean tests/GapCatVZ11/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatVZ11.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatVZ11 "article.tex" "fnv1a64:9ab20ab4d867b5d8" with GapCatVZ11.vocabulary
