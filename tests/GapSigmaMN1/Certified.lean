import GapSigmaMN1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSigmaMN1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSigmaMN1 "article.tex" using GapSigmaMN1.Proofs
