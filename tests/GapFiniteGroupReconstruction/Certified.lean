import GapFiniteGroupReconstruction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiniteGroupReconstruction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiniteGroupReconstruction "article.tex" using GapFiniteGroupReconstruction.Proofs
