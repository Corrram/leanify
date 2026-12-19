import GapGradedLeftIndexEquation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGradedLeftIndexEquation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGradedLeftIndexEquation "article.tex" using GapGradedLeftIndexEquation.Proofs
