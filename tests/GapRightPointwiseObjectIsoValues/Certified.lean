import GapRightPointwiseObjectIsoValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightPointwiseObjectIsoValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightPointwiseObjectIsoValues "article.tex" using GapRightPointwiseObjectIsoValues.Proofs
