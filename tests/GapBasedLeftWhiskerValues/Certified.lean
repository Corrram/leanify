import GapBasedLeftWhiskerValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBasedLeftWhiskerValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBasedLeftWhiskerValues "article.tex" using GapBasedLeftWhiskerValues.Proofs
