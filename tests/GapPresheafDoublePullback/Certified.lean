import GapPresheafDoublePullback.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPresheafDoublePullback.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPresheafDoublePullback "article.tex" using GapPresheafDoublePullback.Proofs
