import GapCurriedYonedaComponentRecoveries.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCurriedYonedaComponentRecoveries.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCurriedYonedaComponentRecoveries "article.tex" using GapCurriedYonedaComponentRecoveries.Proofs
