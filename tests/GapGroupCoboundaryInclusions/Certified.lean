import GapGroupCoboundaryInclusions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGroupCoboundaryInclusions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGroupCoboundaryInclusions "article.tex" using GapGroupCoboundaryInclusions.Proofs
