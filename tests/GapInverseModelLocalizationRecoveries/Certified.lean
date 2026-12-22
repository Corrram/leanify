import GapInverseModelLocalizationRecoveries.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInverseModelLocalizationRecoveries.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInverseModelLocalizationRecoveries "article.tex" using GapInverseModelLocalizationRecoveries.Proofs
