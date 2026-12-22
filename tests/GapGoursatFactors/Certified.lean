import GapGoursatFactors.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGoursatFactors.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGoursatFactors "article.tex" using GapGoursatFactors.Proofs
