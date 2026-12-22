import GapOpSequenceTransformationValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOpSequenceTransformationValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOpSequenceTransformationValues "article.tex" using GapOpSequenceTransformationValues.Proofs
