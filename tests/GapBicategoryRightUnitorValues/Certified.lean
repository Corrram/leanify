import GapBicategoryRightUnitorValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBicategoryRightUnitorValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBicategoryRightUnitorValues "article.tex" using GapBicategoryRightUnitorValues.Proofs
