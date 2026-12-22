import GapIteratedSlices.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIteratedSlices.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIteratedSlices "article.tex" using GapIteratedSlices.Proofs
