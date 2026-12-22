import GapPresieveEqualizerValueRecoveries.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPresieveEqualizerValueRecoveries.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPresieveEqualizerValueRecoveries "article.tex" using GapPresieveEqualizerValueRecoveries.Proofs
