import GapBicategoryRetractInclusions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBicategoryRetractInclusions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBicategoryRetractInclusions "article.tex" using GapBicategoryRetractInclusions.Proofs
