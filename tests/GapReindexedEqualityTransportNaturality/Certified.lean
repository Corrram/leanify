import GapReindexedEqualityTransportNaturality.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReindexedEqualityTransportNaturality.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReindexedEqualityTransportNaturality "article.tex" using GapReindexedEqualityTransportNaturality.Proofs
