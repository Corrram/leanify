import GapLimitPresentationTransports.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLimitPresentationTransports.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLimitPresentationTransports "article.tex" using GapLimitPresentationTransports.Proofs
