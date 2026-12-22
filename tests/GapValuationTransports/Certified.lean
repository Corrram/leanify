import GapValuationTransports.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapValuationTransports.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapValuationTransports "article.tex" using GapValuationTransports.Proofs
