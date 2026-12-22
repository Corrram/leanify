import GapMonicSliceInclusions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonicSliceInclusions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonicSliceInclusions "article.tex" using GapMonicSliceInclusions.Proofs
