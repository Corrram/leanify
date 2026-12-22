import GapCostructuredArrowReconstruction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCostructuredArrowReconstruction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCostructuredArrowReconstruction "article.tex" using GapCostructuredArrowReconstruction.Proofs
