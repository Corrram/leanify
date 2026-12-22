import GapQuotientSequenceData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapQuotientSequenceData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapQuotientSequenceData "article.tex" using GapQuotientSequenceData.Proofs
