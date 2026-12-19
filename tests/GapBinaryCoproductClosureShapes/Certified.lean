import GapBinaryCoproductClosureShapes.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBinaryCoproductClosureShapes.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBinaryCoproductClosureShapes "article.tex" using GapBinaryCoproductClosureShapes.Proofs
