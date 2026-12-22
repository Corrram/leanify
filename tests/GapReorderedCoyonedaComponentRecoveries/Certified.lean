import GapReorderedCoyonedaComponentRecoveries.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReorderedCoyonedaComponentRecoveries.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReorderedCoyonedaComponentRecoveries "article.tex" using GapReorderedCoyonedaComponentRecoveries.Proofs
