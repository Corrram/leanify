import GapPadicReconstruction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPadicReconstruction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPadicReconstruction "article.tex" using GapPadicReconstruction.Proofs
