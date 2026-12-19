import GapPartialValuesAndShapes.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPartialValuesAndShapes.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPartialValuesAndShapes "article.tex" using GapPartialValuesAndShapes.Proofs
