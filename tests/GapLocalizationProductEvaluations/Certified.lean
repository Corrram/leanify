import GapLocalizationProductEvaluations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalizationProductEvaluations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalizationProductEvaluations "article.tex" using GapLocalizationProductEvaluations.Proofs
