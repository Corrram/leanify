import GapPulledCoverBaseValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPulledCoverBaseValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPulledCoverBaseValues "article.tex" using GapPulledCoverBaseValues.Proofs
