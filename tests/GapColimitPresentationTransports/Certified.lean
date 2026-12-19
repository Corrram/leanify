import GapColimitPresentationTransports.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapColimitPresentationTransports.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapColimitPresentationTransports "article.tex" using GapColimitPresentationTransports.Proofs
