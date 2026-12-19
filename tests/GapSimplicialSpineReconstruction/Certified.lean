import GapSimplicialSpineReconstruction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSimplicialSpineReconstruction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSimplicialSpineReconstruction "article.tex" using GapSimplicialSpineReconstruction.Proofs
