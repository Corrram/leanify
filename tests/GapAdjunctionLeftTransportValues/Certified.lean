import GapAdjunctionLeftTransportValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjunctionLeftTransportValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjunctionLeftTransportValues "article.tex" using GapAdjunctionLeftTransportValues.Proofs
