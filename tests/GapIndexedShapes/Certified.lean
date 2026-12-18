import GapIndexedShapes.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIndexedShapes.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIndexedShapes "article.tex" using GapIndexedShapes.Proofs
