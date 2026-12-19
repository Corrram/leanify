import GapLocalizationCriteria.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalizationCriteria.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalizationCriteria "article.tex" using GapLocalizationCriteria.Proofs
